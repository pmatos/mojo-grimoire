import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.LateLiterals
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.OutsideKeywords
import MojoGrimoire.Parse.OutsideMembers
import MojoGrimoire.Check.ArrayMembers

/-!
The constructs outside the subset that only the types of a program find,
by the human's rulings of 2026-12-10 and 2026-12-11:

- a public compile-time member of a value, until compile-time parameters
  are modelled (#977). Only the members of the inferred receiver type
  count (`compileTimeMember`).
- a use of a member of the standard library's `List` whose types the
  model does not have yet, called, read or assigned (#911), until each
  type's own issue models it: the methods that take or give an
  `Optional`, a hasher, a writer, a pointer, an allocation or
  a closure; `__init__` and
  `__deinit__` read without a call; and the private methods and fields that Mojo does not
  hide, such as `_len` and `_realloc` (`unmodelledListMembers`). A name
  that `List` lacks stays `unknownAttribute`, as the compiler reports it;
- a use of a member of an array whose types the model does not have yet
  (`MojoGrimoire.Check.arrayOutsideMembers`), by the same ruling, which
  the ruling on #912 extends to an array. A member of that name of a
  struct, or of a value whose type inference does not give, is checked as
  usual;
- a use of a member of a String that the model has no operation for yet,
  such as `s.find(t)`, by the human's ruling of 2026-12-17 on #243
  (`MojoGrimoire.Check.textMemberOutside`);
- a use of a member of a number that the model has no operation for, such as
  `x.__add__(y)` or `x.reduce_max()`, and a conversion `T(…)` of several
  values (#1331);
- a slice that the model does not run (#1225): one of a struct that
  declares a getter, and of any other value that may have it but a list, an
  array and a view; and a
  `ref` bound to the list a slice gives (#124). A slice whose parts do not
  fit is left to the checker.

The uses of a range that still need a ruling or another feature (#239)
are identified here too. A range initializer is enough to recognize
an annotation naming the overloaded `range`, even when it uses a stored
range or a method that gives one.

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
open MojoGrimoire.Check (callSig findStruct methodSig)

/-- What the typed walk of one body needs: the program as inference reads
it and the type it expects of a returned value
(`FunDecl.inferStart`). -/
structure TypedScope where
  prog : Program
  result : Ty

/-- A member outside the subset. This includes compile-time members,
uses of a range that depend on another feature, members
of a list or array whose types the model lacks, and a struct's static
method called through a value. -/
def TypedScope.memberOutside (sc : TypedScope) (receiver : Option Ty) (m : Name) (call : Bool) :
    Option String := do
  let t ← receiver
  if compileTimeMember sc.prog t m then return s!"the compile-time member `{m}`"
  if let some r := rangeType? t then return ← rangeMemberOutside r m call
  match t with
  | .list _ =>
    -- A supported call already has its sized name (#1218).
    if unmodelledListMembers.contains m || m == "byte_length" ||
        (!call && (m == "__init__" || m == "__deinit__")) then some (outsideListMember m) else none
  | .array .. =>
    if MojoGrimoire.Check.arrayOutsideMembers.contains m then some (outsideArrayMember m) else none
  | .string =>
    if MojoGrimoire.Check.textMemberOutside false call m then some (outsideStringMember m) else none
  | .str _ =>
    if MojoGrimoire.Check.textMemberOutside true call m then some (outsideLiteralMember m) else none
  | .num _ => if unmodelledNumberMembers.contains m then some (outsideNumberMember m) else none
  | .struct "Slice[]" => if m == "indices" then some "the member `indices` of a `Slice`" else none
  | .struct s => if (findStruct sc.prog s).any (·.statics.contains m) then
      some "a static method called through a value" else none
  | _ => none

/-- A postfix on what `len`, `range`, an iteration builtin or a function value
gives, or on a copy of a range, is outside the subset (#206). -/
def outsideBuiltinValue :=
  "a field, element or method of a range's value, or of what a builtin call or a function value gives"

/-- The exclusion for a builtin call or a call of a function value used as a
place. A call that does not resolve is left for the checker. The member of
any other call that returns a value is a place in a temporary that holds the
value (#1599). -/
def TypedScope.boundValue (sc : TypedScope) (env : TyEnv) (e : Expr) : Option String :=
  match e with
  | .callValue .. => some outsideBuiltinValue
  | .call f args =>
    if (callSig sc.prog f) matches .error _ && (env.lookup f).isNone && (f == "len" ||
        (MojoGrimoire.Check.builtinIteration sc.prog f &&
          (env.leafTy sc.prog e).any (some · != env.invalidRange)) ||
        (MojoGrimoire.Check.builtinRange sc.prog f && rangeArity args.length))
    then some outsideBuiltinValue else none
  | _ => none

/-- Whether the place `p` is a member of a value that a call returns, which
neither a `for ref` loop binds nor a transfer moves out of yet; a string
literal is a value of its own. -/
def TyEnv.valueRooted (env : TyEnv) (prog : Program) : Place → Bool
  | .deref _ (.str _) => false
  | .deref _ e => !env.refResult prog e
  | .field p _ | .index p _ | .transferred p => env.valueRooted prog p
  | .var _ => false

/-- A `for ref` loop over a member of a value that a call returns is outside
the subset. -/
def outsideValueLoop := "a `for ref` loop over a member of a call that returns a value"

/-- A transfer out of a member of a value that a call returns is outside the
subset. -/
def outsideValueTransfer := "a transfer out of a member of a call that returns a value"

/-- The construct outside the subset that the slice `m` of the place `p`
is (#1225). A slice of a list, an array or a view is the checker's. The
slices of other values, but for
those that the compiler rejects for their type, are not modelled. -/
def TypedScope.sliceOutside (sc : TypedScope) (env : TyEnv) (p : Place) (receiver : Option Ty)
    (m : Name) : Option String :=
  (sliced m).bind fun _ =>
    let other := some "a slice of a value that is not a `List`"
    match receiver with
    | some (.list _) | some (.array ..) | some (.listIter _ (.view _)) | some .bool | some .noneType => none
    | some (.struct n) => if MojoGrimoire.Check.hasMethod sc.prog (.struct n) "__getitem__" then other else none
    | none => if (env.lookup (MojoGrimoire.Check.splitPlace p).1).isSome then other else none
    | some _ => other

/-- A reference binding outside the subset. A strided list slice
produces a temporary (#124). -/
def refBindingOutside (prog : Program) (env : TyEnv) : Expr → Option String
  | .method p m _ =>
    if (sliceOf m).any (·.strided) then
      let t := env.placeTy prog p
      if (t.bind rangeType?).isSome || (t.isSome && t == env.invalidRange) then none
      else some "a `ref` bound to the list a slice gives"
    else none
  | _ => none

/-- Check a method from its receiver outwards, using the same signature
for argument exclusions, the result type and any further postfix. -/
def TypedScope.methodOutside (sc : TypedScope) (env : TyEnv) (p : Place) (m : Name)
    (args : List Expr) (receiver : Option String × Option Ty) (checkArgs : List Param → Option String) :
    Option String × Option Ty :=
  let (found, t) := receiver
  let sig := t.bind fun u => (methodSig sc.prog u m args.length).toOption
  (found <|> turnsOutside true m <|> sc.memberOutside t m true <|> sc.sliceOutside env p t m <|>
    checkArgs (sig.elim [] (·.params)), env.methodResult t sig args.length)

/-- A variable of a view with no first value is outside the subset (#1225):
nothing tells which elements it may show. -/
def outsideLateView := "a variable of a view with no initial value"

/-- A conditional expression that gives a view is outside the subset (#1225). -/
def outsideViewConditional := "a conditional expression with a view as one of its values"

mutual
/-- The first construct outside the subset and the type of the place.
Carry the type up the path as in `TyEnv.placeTy` so each access examines
its receiver once, even in a chain of subscripts. An unknown type
does not stop the search in the index expressions. -/
def Place.typedOutside (sc : TypedScope) (env : TyEnv) : Place → Option String × Option Ty
  | .var x => (none, env.lookup x)
  | .field p f =>
    let (found, t) := Place.typedOutside sc env p
    (found <|> sc.memberOutside t f false,
      t.bind fun u => (MojoGrimoire.Check.fieldOf sc.prog u f).toOption)
  | .index p i =>
    let (found, t) := Place.typedOutside sc env p
    (found <|> Expr.typedOutside sc env i, env.indexResult t)
  | .transferred p =>
    let r := Place.typedOutside sc env p
    (if env.valueRooted sc.prog p then some outsideValueTransfer else r.1, r.2)
  | .deref _ (.method p m args) =>
    sc.methodOutside env p m args (Place.typedOutside sc env p) (Expr.listTypedOutside sc env args ·)
  | .deref x e =>
    let t := if let .str s := e then some (Ty.str s) else env.placeTy sc.prog (.deref x e)
    let range := if let .copy q := e then ((env.placeTy sc.prog q).bind rangeType?).isSome else false
    (Expr.typedOutside sc env e <|> sc.boundValue env e <|> (if range then some outsideBuiltinValue else none), t)

/-- The first construct outside the subset in the inferred expression `e`,
in the order of its text. -/
def Expr.typedOutside (sc : TypedScope) (env : TyEnv) : Expr → Option String
  | .int _ | .num _ | .bool _ | .str _ => none
  | .place (.var _) | .transfer (.var _) | .copy (.var _) => none
  | .transfer p =>
    if env.valueRooted sc.prog p then some outsideValueTransfer else (Place.typedOutside sc env p).1
  | .place p | .copy p => (Place.typedOutside sc env p).1
  | .funRef f => functionValueOutside sc.prog f
  | .callValue t c args =>
    let params := match t with
      | .fn ps _ _ => MojoGrimoire.Check.fnParamList ps
      | _ => []
    Expr.typedOutside sc env c <|> Expr.listTypedOutside sc env args params
  | .call "$if" [c, a, b] =>
    if [a, b].any fun e => (inferExpr sc.prog env .unknown e).2.any (· matches .listIter _ (.view _)) then
      some outsideViewConditional
    else Expr.listTypedOutside sc env [c, a, b] []
  | .call f args =>
    let sig := if (env.lookup f).isSome then none else (callSig sc.prog f).toOption
    let receiver := if MojoGrimoire.Check.stringLiteralCall f then Ty.str "" else .string
    let member := (MojoGrimoire.Check.stringMethod f).bind (sc.memberOutside (some receiver) · true)
    (keywordName? f).map outsideKeyword <|> indicesOutside f <|> turnsOutside (env.lookup (calleeName f)).isSome f <|>
      member <|> numberCallOutside sc.prog f args <|> env.rangeCallOutside sc.prog f args <|> Expr.listTypedOutside sc env args (sig.elim [] (·.params))
  | .method p m args =>
    (sc.methodOutside env p m args (Place.typedOutside sc env p) (Expr.listTypedOutside sc env args ·)).1
  | .unary _ a => Expr.typedOutside sc env a
  | .binary _ a b => Expr.typedOutside sc env a <|> Expr.typedOutside sc env b
  | .list _ es | .listInit _ es => Expr.listTypedOutside sc env es
  | .withDrops e _ _ _ | .temp _ e => Expr.typedOutside sc env e

/-- Walk the expressions and their matching parameters in source order. -/
def Expr.listTypedOutside (sc : TypedScope) (env : TyEnv) (es : List Expr)
    (params : List Param := []) : Option String :=
  match es with
  | [] => none
  | e :: es => Expr.typedOutside sc env e <|> env.rangeArgOutside sc.prog params.head? e <|> env.lateLiteral sc.prog e es <|>
      Expr.listTypedOutside sc env es params.tail
end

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
    let k' ← Stmt.blockTypedOutside sc env (k + 1) a
    pure (← Stmt.blockTypedOutside sc env k' b, env)
  | .whileLoop c body => do
    foundTyped k (Expr.typedOutside sc env (inferCond sc.prog env (bindExpr sc.prog env c)))
    pure (← Stmt.blockTypedOutside sc env (k + 1) body, env)
  | st => do
    let st := bindCalls sc.prog env st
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
    unless (storage matches .list _ | .array .. | .listIter ..) || (rangeType? storage).isSome ||
        storage == invalidRangeResult do throw (k, .loopHeader)
    unless env.coveredBinding sc.prog b source storage do throw (k, .expression outsideBinding)
    let inner := (env.forLoop sc.prog x source storage (env.refResult sc.prog source) b).inner
    foundTyped k (Expr.typedOutside sc env source)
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
body is read as inference reads it, with its builtin type names bound,
the types that a variable hides marked, `Self` resolved, and shadowing
variables renamed, and with the structs that the declarations resolve in their order, `resolved`. -/
def Declared.typedOutside (raw prog : Program) (resolved : List Name)
    (d : Declared) (lines : List Nat)
    : Option (Nat × TypedExclusion) :=
  let fd := FunDecl.markHidden (FunDecl.bindBuiltin raw d.decl)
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
