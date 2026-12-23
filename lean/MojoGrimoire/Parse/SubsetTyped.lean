import MojoGrimoire.Parse.OutsideExpressions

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
  | .deref _ (.binary ..) | .deref _ (.withDrops (.binary ..) ..) => true
  | .field p _ | .index p _ | .transferred p => inOperatorResult p
  | _ => false

/-- The exclusion of a write to the place `p`, if any (`outsideOperatorWrite`). -/
def writeOutside (p : Place) : Option String :=
  if inOperatorResult p then some outsideOperatorWrite else none

/-- The first construct outside the subset in the inferred statement `st`,
but in the blocks it holds. -/
def Stmt.ownTypedOutside (sc : TypedScope) (env : TyEnv) : Stmt → Option String
  | .decl _ (.struct "range") (some e) =>
    if (env.lookup "range").isNone && env.rangeAnnotation sc.prog e then some outsideRange
    else Expr.typedOutside sc env e
  | .decl _ (.listIter _ (.view _)) none => some outsideLateView
  | .decl _ _ init | .ret init => init.bind (Expr.typedOutside sc env)
  | .refDecl _ e => refBindingOutside sc.prog env e <|> Expr.typedOutside sc env e
  | .expr e@(.call f (.place p :: _)) =>
    (if augOps.any (·.1 == f) then writeOutside p else none) <|> Expr.typedOutside sc env e
  | .expr e | .discard e => Expr.typedOutside sc env e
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
  match (patternMeaning prog env (.var subjectName) t false p).run 0 with
  | .ok (m, _) =>
    let typed (part : Part) : Part := match part.rest with
      | some r => { part with ty := (inferExpr prog env .unknown (r.value part.place)).2.getD .unknown }
      | none => part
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
    foundTyped k (Expr.typedOutside sc env (inferCond sc.prog env (bindExpr sc.prog env c)))
    let inner := env.matching sc.prog c
    let k' ← Stmt.blockTypedOutside sc inner (k + 1) a
    pure (← Stmt.blockTypedOutside sc env k' b, if c matches .call "$guardcase" _ then inner else env)
  | .whileLoop c body => do
    foundTyped k (Expr.typedOutside sc env (inferCond sc.prog env (bindExpr sc.prog env c)))
    pure (← Stmt.blockTypedOutside sc (env.matching sc.prog c) (k + 1) body, env)
  | st => do
    if let some (x, t) := env.namedPart? st then return (k + 1, env.push x t)
    let st := bindCalls sc.prog env (env.entering sc.prog st)
    let st := (sliceWrite sc.prog env (inferExpr sc.prog env .unknown) st).getD st
    let (st', env') := inferSimpleStmt sc.prog sc.result env st
    foundTyped k (Stmt.ownTypedOutside sc env st')
    pure (k + 1, env')

/-- Test the iterable of a loop before the rest of the header. -/
def Stmt.blockTypedOutside (sc : TypedScope) (env : TyEnv) (k : Nat) :
    List Stmt → Except (Nat × TypedExclusion) Nat
  | [] => pure k
  | st@(.whileLoop (.call f [source]) (.decl x _ none :: body)) :: rest => do
    let some b := loopBinding? f | do
      let (k', env') ← Stmt.typedOutside sc env k st
      Stmt.blockTypedOutside sc env' k' rest
    let (source, t) := inferExpr sc.prog env .unknown (bindExpr sc.prog env source)
    let storage := t.getD .unknown
    unless storage == invalidRangeResult || env.walkable sc.prog source storage do throw (k, .loopHeader)
    unless env.bindable sc.prog b source storage do throw (k, .expression outsideBinding)
    let inner := (env.forLoop sc.prog x source storage b).inner
    (iteratorLeaves 64 source).forM fun e => foundTyped k (Expr.typedOutside sc env e)
    if let .place p := source then
      if b == .ref && env.valueRooted sc.prog p then throw (k, .expression outsideValueLoop)
    let k' ← Stmt.blockTypedOutside sc inner (k + 2) body
    Stmt.blockTypedOutside sc env k' rest
  | st :: rest => do
    let (k', env') ← Stmt.typedOutside sc env k st
    Stmt.blockTypedOutside sc env' k' rest
end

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
  let fd := FunDecl.mapIn id (explicitCall raw) d.decl
  let fd := FunDecl.markHidden (FunDecl.bindBuiltin raw fd)
  let fd := FunDecl.withTuples prog (FunDecl.unshadow (d.owner.elim fd (FunDecl.withSelf · fd)))
  let (result, _, env) := FunDecl.inferStart resolved fd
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
  let prog := supplyComparisons (supplyTraitMethods (renameOverloads
    (inferWithTuples (unshadow (resolveSelf (markHidden raw)))).1))
  let resolved := MojoGrimoire.Check.resolvedInOrder prog
  bodies.findSome? fun (d, lines) => d.typedOutside raw prog resolved lines

end MojoGrimoire.Parse
