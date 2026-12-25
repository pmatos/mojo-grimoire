import MojoGrimoire.Parse.ComprehensionTypes
import MojoGrimoire.Parse.OutsideExpressions
import MojoGrimoire.Parse.ShownBytes

/-!
The statements of a body that hold a construct outside the subset which only
the types find (`MojoGrimoire.Parse.Expr.typedOutside`).

The walk follows the subset's (`MojoGrimoire.Parse.Stmt.blockOutside`),
statement by statement in the order of the file, each before the
statements it holds, and reports the line where the statement starts. It
infers each statement as inference does, from the types of the variables
declared before it (`MojoGrimoire.Parse.inferSimpleStmt`), and looks at what
inference makes of it: the type of a member's receiver, and the method
that an operator calls.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Assigning to `q.__init__` or `q.__deinit__` of a list or to a
method of a range inspects only `q`. Validation rejects an assignment
to the method itself (`MojoGrimoire.Check.memberTy`). -/
def TypedScope.assigned (sc : TypedScope) (env : TyEnv) : Place → Place
  | p@(.field q m) =>
    let t := env.placeTy sc.prog q
    if ((m == "__init__" || m == "__deinit__") && (t matches some (.list _))) ||
        (MojoGrimoire.Check.boundRangeMethod m && (t.bind rangeType?).isSome)
    then q else p
  | p => p

/-- A write to a field or an element of an operator's result, which the
model has no location for (#238). -/
def outsideOperatorWrite := "a write to a field or element of an operator's result"

/-- Whether the place `p` lies in the result of an operator. -/
def inOperatorResult : Place → Bool
  | .deref _ (.binary ..) | .deref _ (.unary ..) | .deref _ (.withDrops (.binary ..) ..) => true
  | .field p _ | .index p _ | .transferred p => inOperatorResult p
  | _ => false

/-- The exclusion of a write to the place `p`, if any (`outsideOperatorWrite`).
The whole result of an operator is no place that a statement can write. -/
def writeOutside (p : Place) : Option String :=
  if !(p matches .deref ..) && inOperatorResult p then some outsideOperatorWrite else none

/-- The first construct outside the subset in the inferred statement `st`,
but in the blocks it holds. -/
def Stmt.ownTypedOutside (sc : TypedScope) (env : TyEnv) : Stmt → Option String
  | .decl _ (.struct "range") (some e) =>
    if (env.lookup "range").isNone && env.rangeAnnotation sc.prog e then some outsideRange
    else Expr.typedOutside sc env e
  | .decl _ (.listIter _ (.view _)) none => some outsideLateView
  | .decl _ t init => env.pointersOutside t <|> init.bind (Expr.typedOutside sc env)
  | .ret init => init.bind (Expr.typedOutside sc env)
  | .refDecl _ e => refBindingOutside sc.prog env e <|> Expr.typedOutside sc env e
  | .expr e@(.call f (.place p :: _)) =>
    (if augOps.any (·.1 == f) then writeOutside p else none) <|> Expr.typedOutside sc env e
  | .expr e | .discard e => Expr.typedOutside sc env (resultUnused e)
  | .assign p e =>
    writeOutside p <|> (Place.typedOutside sc env (sc.assigned env p)).1 <|> Expr.typedOutside sc env e
  | .print args => Expr.listTypedOutside sc env args
  | .ifElse c _ _ | .whileLoop c _ => Expr.typedOutside sc env c
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => none

/-- The result of a malformed range call during this walk alone. The
mark follows copies and aliases without granting the result any fields
or methods. A loop over it still allows the call's own error to surface. -/
def invalidRangeResult : Ty := hiddenTy "$invalidRange"

/-- Within a body, a unsupported iterable excludes the whole `for` at its
header, before the iterable or a body that shares its line (#239). -/
inductive TypedExclusion where
  | loopHeader
  | expression (message : String)

/-- Fails with the construct `found`, if any, of the statement whose index
is `k`. -/
def foundTyped (k : Nat) : Option String → Except (Nat × TypedExclusion) Unit
  | some m => throw (k, .expression m)
  | none => pure ()

/-- The variable that stands for the subject of a `match` during this walk
alone. -/
def subjectName : Name := "$subject"

/-- The types in scope with the parts of the subject that the pattern `p`
names, each with its type. -/
def TyEnv.withParts (env : TyEnv) (prog : Program) (p : Expr) : TyEnv :=
  let t := (env.lookup subjectName).getD .unknown
  match (patternMeaning prog env (.var subjectName) t .whole p).run true |>.run 0 with
  | .ok (m, _) =>
    let typed (part : Part) : Part := match part.rest with
      | some r => { part with ty := (inferExpr prog env .unknown (r.value part.ty part.place)).2.getD .unknown }
      | none => part
    let env := readTypes prog env m.tests
    { env with parts := (m.names.head?.getD {}).parts.map typed }
  | .error _ => { env with parts := [] }

/-- The types in scope in the first block of the `if` or the loop of the
condition `c`, which may be the head of a statement that takes a pattern. -/
def TyEnv.matching (env : TyEnv) (prog : Program) (c : Expr) : TyEnv :=
  let subject (e : Expr) : TyEnv :=
    env.push subjectName ((inferExpr prog env .unknown (bindExpr prog env e)).2.getD .unknown)
  match c with
  | .call "$match" [e] => subject e
  | .call "$of" [p] => env.withParts prog p
  | .call "$ifcase" [p, e] | .call "$guardcase" [p, e] => (subject e).withParts prog p
  | _ => env

/-- The name that the statement `st` gives a part of a subject, with the type
of the part, if it is such a statement. -/
def TyEnv.namedPart? (env : TyEnv) : Stmt → Option (Name × Ty)
  | .decl x _ (some (.call f [.int (.ofNat i)])) | .refDecl x (.call f [.int (.ofNat i)]) => do
    guard (BindingKind.all.any (·.part == f))
    let p ← env.parts.find? (·.index == i)
    pure (x, p.ty)
  | _ => none

/-- What the walk of a comprehension needs of an expression `e` in it: `walk`
finds nothing in the comprehensions that `e` holds itself, and `e` is given
with a typed variable for each (`BodyScope.typedStandIn`). -/
def TypedScope.withoutComps (sc : TypedScope) (walk : TyEnv → Expr → Except TypedExclusion Unit)
    (env : TyEnv) (e : Expr) : Except TypedExclusion (Expr × TyEnv) := do
  (Stmt.comprehensions (.discard e)).forM (walk env)
  pure ((Expr.visit (BodyScope.typedStandIn { prog := sc.prog, result := sc.result, out := none }) e).run env)

/-- Fails with the construct `found`, if any. -/
def foundWithin : Option String → Except TypedExclusion Unit
  | some m => throw (.expression m)
  | none => pure ()

/-- Tests the iterable of a loop before the rest of its header, and gives the
types in scope in the loop's body: `source` is the inferred iterable of the type
`storage`, whose elements `x` holds as `b` says. -/
def TypedScope.loopOutside (sc : TypedScope) (env : TyEnv) (x : Name) (b : LoopBinding)
    (source : Expr) (storage : Ty) : Except TypedExclusion TyEnv := do
  if let some loop := env.viewTupleLoop? sc.prog x source then
    (iteratorLeaves 64 source).forM fun e => foundWithin (Expr.typedOutside sc env e)
    return loop.inner
  unless storage == invalidRangeResult || env.walkable sc.prog source storage && !isTextSpan storage do
    throw .loopHeader
  unless env.bindable sc.prog b source storage do throw (.expression outsideBinding)
  (iteratorLeaves 64 source).forM fun e => foundWithin (Expr.typedOutside sc env e)
  if let .place p := source then
    if b == .ref && env.valueRooted sc.prog p then throw (.expression outsideValueLoop)
  pure (env.forLoop sc.prog x source storage b).inner

/-- Tests the iterable `source` of a loop as `loopOutside` does, and gives the
types in scope in the loop's body. A loop over a dictionary
(`TyEnv.dictLoop?`) passes. -/
def TypedScope.iterableOutside (sc : TypedScope) (env : TyEnv) (x : Name) (b : LoopBinding)
    (source : Expr) : Except TypedExclusion TyEnv := do
  let source := bindExpr sc.prog env source
  if let some loop := env.dictLoop? sc.prog (inferExpr sc.prog env .unknown) x source b then
    return loop.inner
  let raw := source
  -- The functions that make an iterator of others ask for traits that have no rule here (#2047).
  if let .call f args := raw then
    if iteratorFunctions.contains f && args.any fun a =>
        (inferExpr sc.prog env .unknown a).2.any fun t =>
          (ownIterable? sc.prog t).isSome && Check.conformsTo sc.prog t "Iterable" then throw .loopHeader
  let (source, t) := env.loopSource sc.prog source
  if (ownIterable? sc.prog (t.getD .unknown)).isSome then
    unless env.ownWalkable sc.prog raw (t.getD .unknown) do throw .loopHeader
    foundWithin (Expr.typedOutside sc env source)
    return (env.loopOver sc.prog x raw b []).2.inner
  sc.loopOutside env x b source (t.getD .unknown)

/-- What a comprehension is whose list of views the model can't follow to one
place, or that puts views in other collections. -/
def outsideGathered := "a comprehension of views of several texts, or one that no list of views is"

/-- Walks the comprehension with the clauses `e` by `walk`, and tells one that
gives views when it is not known what they are taken from. -/
def TypedScope.gathered (sc : TypedScope) (walk : TyEnv → Expr → Except TypedExclusion Bool)
    (env : TyEnv) (e : Expr) : Except TypedExclusion Unit := do
  if (← walk env e) && (env.noViews sc.prog e).isNone then throw (.expression outsideGathered)

/-- Walks the elements `es` that a comprehension gathers, of which those that
are views need a `fit`, and gives whether there are any. The comprehensions in
them are walked by `walk`. -/
def TypedScope.elementsOutside (sc : TypedScope) (walk : TyEnv → Expr → Except TypedExclusion Bool)
    (env : TyEnv) (es : List Expr) (fit : Ty → Bool) : Except TypedExclusion Bool := do
  let views ← es.mapM fun e => do
    let (e, env) ← sc.withoutComps (sc.gathered walk) env e
    let (e, t) := inferExpr sc.prog env .unknown (bindExpr sc.prog env e)
    foundWithin (Expr.typedOutside sc env e)
    let view := t.any MojoGrimoire.Check.isView
    if view && !t.any fit then throw (.expression outsideGathered)
    pure view
  pure (views.any id)

/-- Walks the clauses of a comprehension as the loops and tests that they
stand for (#1826), and gives whether its elements are views of a text. The
number bounds how many it walks. -/
def TypedScope.clausesOutside (sc : TypedScope) : Nat → TyEnv → Expr → Except TypedExclusion Bool
  | n + 1, env, .call "$each" es => sc.elementsOutside (sc.clausesOutside n) env es fun t => t == textSpan
  | n + 1, env, .call "$member" es | n + 1, env, .call "$pair" es => sc.elementsOutside (sc.clausesOutside n) env es fun _ => false
  | n + 1, env, .call "$when" [c, e] => do
    let (c, inner) ← sc.withoutComps (sc.gathered (sc.clausesOutside n)) env c
    foundWithin (Expr.typedOutside sc inner (inferCond sc.prog inner (bindExpr sc.prog inner c)))
    sc.clausesOutside n env e
  | n + 1, env, .call f [target, source, e] => do
    let b := (loopBinding? f).getD .plain
    let (source, env) ← sc.withoutComps (sc.gathered (sc.clausesOutside n)) env source
    let (x, parts) := loopTarget b target
    let inner ← sc.iterableOutside env x b source
    let inner := parts.zipIdx.foldl (init := inner) fun env (s, k) =>
      ((inferUnpack sc.prog sc.result env s (parts.drop (k + 1)) false).map (·.2)).getD (inferSimpleStmt sc.prog sc.result env s).2
    sc.clausesOutside n inner e
  | _, _, _ => pure false

/-- Walks the comprehensions in the own expressions of the statement `s`,
whose index is `k`, and gives `s` with a typed variable for each, and the
types in scope with these. A list made of an iterable (`TyEnv.gathers`) has one too. -/
def Stmt.compsOutside (sc : TypedScope) (env : TyEnv) (k : Nat) (s : Stmt) :
    Except (Nat × TypedExclusion) (Stmt × TyEnv) := do
  if !Stmt.makesLists s then return (s, env)
  let (s, _) := (Stmt.visit (freshTargets clauseDepth) s).run env.vars.length
  ((Stmt.comprehensions s).forM (sc.gathered (sc.clausesOutside clauseDepth) env)).mapError (k, ·)
  pure ((Stmt.visit (BodyScope.typedStandIn { prog := sc.prog, result := sc.result, out := none }) s).run env)

/-- The expression `e` that the statement with the index `k` evaluates before
its blocks, as `Stmt.compsOutside` gives those of a statement. -/
def TypedScope.headOutside (sc : TypedScope) (env : TyEnv) (k : Nat) (e : Expr) :
    Except (Nat × TypedExclusion) (Expr × TyEnv) := do
  if !Stmt.makesLists (.discard e) then return (e, env)
  let (s, env) ← Stmt.compsOutside sc env k (.discard e)
  pure (if let .discard e := s then (e, env) else (e, env))

/-- What the statement `st` of a pattern, before the statements `rest`, stands
for, with the types in scope after it, when the pattern takes apart a tuple
literal that holds a view (`ownParts?`). -/
def TypedScope.ownPattern (sc : TypedScope) (env : TyEnv) (st : Stmt) (rest : List Stmt) : Option (List Stmt × TyEnv) := do
  guard !(Stmt.names compCall st)
  let st := bindCalls sc.prog env (env.entering sc.prog st)
  match st with
  | .decl h _ (some e) =>
    if isUnpacked h then
      let _ ← ownParts? sc.prog env h (partsOf h (patternSplit rest).1).length e
    else guard (inOwn st)
  | _ => guard (inOwn st)
  inferUnpack sc.prog sc.result env st rest false
where
  /-- Whether `s` takes a part that a variable of its own holds. -/
  inOwn (s : Stmt) : Bool := (stmtPart? s).any fun (h, k) => (env.lookup (ownPart h k)).isSome

mutual
/-- Walks an ordinary statement `st`, whose index is `k`, where the names
of `env` are in scope. A `for` header is handled in `Stmt.blockTypedOutside`. As
`Stmt.outside` does, fails with the index of the
statement that holds the first construct outside the subset that the
types find, and the construct, or gives the index after `st` and those it
holds, and the types in scope after it. The condition of an `if` or a
loop is inferred as a condition (`inferCond`), and its blocks statement
by statement. -/
def Stmt.typedOutside (sc : TypedScope) (env : TyEnv) (k : Nat) :
    Stmt → Except (Nat × TypedExclusion) (Nat × TyEnv)
  | .ifElse c a b => do
    let (c, inner) ← sc.headOutside env k c
    foundTyped k (Expr.typedOutside sc inner (inferCond sc.prog inner (bindExpr sc.prog inner c)))
    let inner := env.matching sc.prog c
    let k' ← Stmt.blockTypedOutside sc inner (k + 1) a
    pure (← Stmt.blockTypedOutside sc env k' b, if c matches .call "$guardcase" _ then inner else env)
  | .whileLoop c body => do
    let (c, inner) ← sc.headOutside env k c
    foundTyped k (Expr.typedOutside sc inner (inferCond sc.prog inner (bindExpr sc.prog inner c)))
    pure (← Stmt.blockTypedOutside sc (env.matching sc.prog c) (k + 1) body, env)
  | st => do
    if let some (x, t) := env.namedPart? st then return (k + 1, env.push x t)
    let (st, env) ← Stmt.compsOutside sc env k st
    let st := bindCalls sc.prog env (env.entering sc.prog st)
    if let .assign (.index l _) _ := st then
      if env.viewList sc.prog l then throw (k, .expression "an assignment to an element of a list of views")
    let st := (sliceWrite sc.prog env (inferExpr sc.prog env .unknown) st).getD st
    let st' := (inferSimpleStmt sc.prog sc.result env st).1
    foundTyped k (Stmt.ownTypedOutside sc env st')
    -- The names of a list pattern have types once they are taken.
    pure (k + 1, (inferSimpleStmt sc.prog sc.result env (env.takeElement sc.prog st)).2)

/-- Test the iterable of a loop before the rest of the header. -/
def Stmt.blockTypedOutside (sc : TypedScope) (env : TyEnv) (k : Nat) :
    List Stmt → Except (Nat × TypedExclusion) Nat
  | [] => pure k
  | st@(.whileLoop (.call f [written]) (.decl x _ none :: body)) :: rest => do
    let some b := loopBinding? f | do
      let (k', env') ← Stmt.typedOutside sc env k st
      Stmt.blockTypedOutside sc env' k' rest
    let (source, outer) ← sc.headOutside env k written
    let inner ← (sc.iterableOutside outer x b source).mapError (k, ·)
    if let .list _ es := written then
      if (inner.lookup x).any MojoGrimoire.Check.isView && env.usesShown es body then throw (k, .expression outsideViewList)
    let k' ← Stmt.blockTypedOutside sc inner (k + 2) body
    Stmt.blockTypedOutside sc env k' rest
  | st :: rest => do
    if let some (ss, env') := sc.ownPattern env st rest then
      let _ ← ss.foldlM (init := env) fun env s => do
        foundTyped k (Stmt.ownTypedOutside sc env s)
        pure (inferSimpleStmt sc.prog sc.result env s).2
      return ← Stmt.blockTypedOutside sc env' (k + 1) rest
    let (k', env') ← Stmt.typedOutside sc env k st
    if env'.changedText sc.prog st rest then throw (k, .expression outsideShownBytes)
    if env'.keepsViews st rest then throw (k, .expression outsideViewList)
    Stmt.blockTypedOutside sc env' k' rest
end

mutual
/-- The statements `body` with each loop over one of the parameters `*xs`, `xs`,
or over another name of it, as a plain loop over `xs`. -/
def packLoops (xs : List Name) : List Stmt → List Stmt
  | [] => []
  | .refDecl y (.place (.var x)) :: rest =>
    .refDecl y (.place (.var x)) :: packLoops (if xs.contains x then y :: xs else xs) rest
  | s :: rest => packLoop xs s :: packLoops xs rest

/-- The statement `s` with its loops as `packLoops` gives them. -/
def packLoop (xs : List Name) : Stmt → Stmt
  | .ifElse c a b => .ifElse c (packLoops xs a) (packLoops xs b)
  | .whileLoop c body =>
    let c := match c with
      | .call f [.place (.var y)] | .call f [.transfer (.var y)] =>
        if (loopBinding? f).isSome && xs.contains y then .call forHeader [.place (.var (xs.getLastD y))] else c
      | c => c
    .whileLoop c (packLoops xs body)
  | s => s
end

/-- The function `fd` with each `*xs: X` read as a list of `X`, which
holds the same elements for this walk (#1917). -/
def FunDecl.packsAsLists (fd : FunDecl) : FunDecl :=
  let fd := takingDictionary fd
  let xs := fd.params.filterMap (packOf? ·.name)
  if xs.isEmpty then fd else
    { fd with body := packLoops xs fd.body, params := fd.params.map fun p =>
        if isPack p.name then { p with name := bareName p.name, ty := .list p.ty } else p }

/-- The first construct outside the subset that the types find in the body
of the function `d`, as declared in the program `raw`, which inference
reads as `prog`, at the line where its statement starts: `lines` gives
the line of each statement of the body, in the order of the walk. The
body is read as inference reads it, with its written type arguments
(`explicitCall`) and builtin type names bound,
the types that a variable hides marked, `Self` resolved, and shadowing
variables renamed, and with the structs that the declarations resolve in their order, `resolved`. -/
def Declared.typedOutside (raw prog : Program) (resolved : List Name)
    (d : Declared) (lines : List Nat)
    : Option (Nat × TypedExclusion) :=
  let fd := FunDecl.mapIn id (explicitCall raw) (FunDecl.packsAsLists d.decl)
  let fd := FunDecl.markHidden (FunDecl.bindBuiltin raw fd)
  let fd := FunDecl.withTuples prog (FunDecl.unshadow (d.owner.elim fd (FunDecl.withSelf · fd)))
  let (result, _, env) := FunDecl.inferStart prog resolved fd
  let env := { env with invalidRange := some invalidRangeResult }
  match Stmt.blockTypedOutside ⟨prog, result⟩ env 0 fd.body with
  | .error (k, reason) => some (lines.getD k 0, reason)
  | .ok _ => none

/-- The first construct outside the subset that the types find in the
program `raw`, as parsed, in the order
of its file: `bodies` gives each function, method, initializer and
destructor in that order, as declared, with the lines of its
statements. -/
def typedOutsideSubset (raw : Program)
    (bodies : List (Declared × List Nat)) : Option (Nat × TypedExclusion) :=
  let prog := (withPacks (withKeywords (supplyComparisons (supplyTraitMethods (renameInits (renameOverloads
    (inferWithTuples (unshadow (resolveSelf (markHidden (withCalledValues raw))))).1)))))).indexed
  let resolved := MojoGrimoire.Check.resolvedInOrder prog
  bodies.findSome? fun (d, lines) => d.typedOutside raw prog resolved lines

end MojoGrimoire.Parse
