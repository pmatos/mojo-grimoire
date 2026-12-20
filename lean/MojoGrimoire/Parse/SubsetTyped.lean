import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.BuiltinNames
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
  such as `s.find(t)` or `s * 2`, by the human's ruling of 2026-12-17 on
  #243 (`MojoGrimoire.Check.unmodelledStringMembers`);
- a slice that the model does not run (#1225): a slice of a list with no
  step, which gives a `Span`; one of any other value that may have it; and a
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
declared before it (`MojoGrimoire.Parse.inferStmt`), and looks at what
inference makes of it: the type of a member's receiver, and the method
that an operator calls.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core
open MojoGrimoire.Check (callSig findStruct methodSig)

/-- The members of the standard library's `List` that the pinned compiler
has and whose types the model does not have yet (#911). The others that
the model does not run, `__add__`, `__iadd__`, `__mul__`,
and `__imul__`, take and give types it has, and
stay unknown attributes until their own issues (#908). -/
def unmodelledListMembers : List Name :=
  ["try_index", "__hash__", "write_to", "write_repr_to",
   "unsafe_ptr", "unsafe_take_allocation", "deinit_with",
   "_storage", "_storage_ptr", "_unsafe_next_uninit_ptr", "_dangling_storage",
   "_dealloc_storage", "_write_self_to", "_PointerType", "_InteriorOrigin"]

/-- What the typed walk of one body needs: the program as inference reads
it and the type it expects of a returned value and its `out` result
(`FunDecl.inferStart`). -/
structure TypedScope where
  prog : Program
  result : Ty
  out : Option Name

/-- The public compile-time members of a value of type `t` (#977).
A list and an array name their element and iterator types. An ordinary
struct has the move and destruction flags, but the copy flag requires
copying. An explicit field or method of the struct keeps its meaning. -/
def compileTimeMember (prog : Program) (t : Ty) (m : Name) : Bool :=
  let copy := m == "__unsafe_is_trivially_copyable"
  let flag := copy || m == "__unsafe_is_trivially_movable" || m == "__unsafe_is_trivially_deinitable"
  let scalar := flag || ["MIN", "MAX", "ConversionToPythonErrorType"].contains m
  match t with
  | .list _ | .array .. =>
    flag || ["T", "IteratorType", "IteratorOwnedType"].contains m
  | .string => flag
  | .bool => scalar
  | .int => scalar || ["MIN_FINITE", "MAX_FINITE", "dtype", "DTYPE", "length",
    "device_type", "ParamListType", "static_value", "is_static_value", "is_tuple", "is_value"].contains m
  | .struct s =>
    if let some r := rangeType? t then
      flag || ["Element", "IteratorType", "ReversedType", "dtype"].contains m ||
        (r.form == .strided && m == "forward")
    else flag && (findStruct prog s).any fun sd =>
      (!copy || sd.copying != .none) && (MojoGrimoire.Check.fieldTy sd m).isNone &&
        (MojoGrimoire.Check.findMethod sd m).isNone
  | _ => false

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
    if MojoGrimoire.Check.unmodelledStringMembers.contains m then some (outsideStringMember m)
    else none
  | .str _ =>
    if MojoGrimoire.Check.unmodelledLiteralMembers.contains m then some (outsideLiteralMember m)
    else none
  | .struct s => if (findStruct sc.prog s).any (·.statics.contains m) then
      some "a static method called through a value" else none
  | _ => none

/-- Whether the signature `sig` of a callee that takes `n` arguments returns
a value. With another number of arguments, the checker reports the call. -/
def returnsValue (n : Nat) (sig : MojoGrimoire.Check.Signature) : Bool :=
  sig.origin.isNone && sig.params.length == n

/-- A postfix on a call that produces a value is outside the subset (#206). -/
def outsideValueCall := "a field, element or method of a call that returns a value"

/-- The exclusion for a function call or a copy used as a place. A call
that does not resolve is left for the checker. Method calls share the
receiver type of the walk in `TypedScope.methodOutside`. -/
def TypedScope.boundValue (sc : TypedScope) (env : TyEnv) (e : Expr) : Option String :=
  match e with
  | .call f args => match callSig sc.prog f with
    | .ok sig => if returnsValue args.length sig then some outsideValueCall else none
    | .error _ =>
      if (env.lookup f).isNone && (f == "len" ||
          (MojoGrimoire.Check.builtinIteration sc.prog f &&
            (env.leafTy sc.prog e).any (some · != env.invalidRange)) ||
          (MojoGrimoire.Check.builtinRange sc.prog f && rangeArity args.length))
      then some outsideValueCall else none
  | .callValue (.fn ps r _) _ args =>
    if returnsValue args.length (MojoGrimoire.Check.fnSig ps r) then some outsideValueCall else none
  | .copy p =>
    let sig := (env.placeTy sc.prog p).bind fun u => (methodSig sc.prog u "copy" 0).toOption
    if sig.any (returnsValue 0) then some outsideValueCall else none
  | _ => none

/-- Whether a part of a slice of type `t` fits one, or has no type. -/
def sliceBoundFits : Option Ty → Bool
  | none | some .int | some .noneType | some .unknown => true
  | _ => false

/-- The construct outside the subset that the slice `m` of the place `p`
with the parts `args` is (#1225). A contiguous slice of a list whose parts
fit gives a `Span`, which the model lacks; one whose parts do not fit is
the checker's error. The slices of an array and of other values, but for
those that the compiler rejects for their type, are not modelled either. -/
def TypedScope.sliceOutside (sc : TypedScope) (env : TyEnv) (p : Place) (receiver : Option Ty)
    (m : Name) (args : List Expr) : Option String :=
  (sliced m).bind fun s =>
    let other := some "a slice of a value that is not a `List`"
    match receiver with
    | some (.list _) =>
      if (sliceOf m).isSome && !s.strided &&
          args.all fun a => !(a matches .list ..) &&
            sliceBoundFits (inferExpr sc.prog env .unknown a).2 then
        some "a contiguous slice, which gives a `Span`" else none
    | some (.array ..) => if s.strided then none else other
    | some (.struct n) => if MojoGrimoire.Check.hasMethod sc.prog (.struct n) "__getitem__" then other else none
    | some .bool => none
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
    (args : List Expr) (receiver : Option String × Option Ty) (checkArgs : List Param → Option String)
    (asPlace : Bool) : Option String × Option Ty :=
  let (found, t) := receiver
  let sig := t.bind fun u => (methodSig sc.prog u m args.length).toOption
  let excluded := found <|> sc.memberOutside t m true <|> sc.sliceOutside env p t m args <|>
    checkArgs (sig.elim [] (·.params))
  let value := asPlace && !MojoGrimoire.Check.searchResult t m && sig.any (returnsValue args.length)
  (excluded <|> (if value then some outsideValueCall else none), env.methodResult t sig args.length)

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
  | .transferred p => Place.typedOutside sc env p
  | .deref _ (.method p m args) =>
    sc.methodOutside env p m args (Place.typedOutside sc env p) (Expr.listTypedOutside sc env args ·) true
  | .deref x e =>
    let t := if let .str s := e then some (Ty.str s) else env.placeTy sc.prog (.deref x e)
    (Expr.typedOutside sc env e <|> sc.boundValue env e, t)

/-- The first construct outside the subset in the inferred expression `e`,
in the order of its text. -/
def Expr.typedOutside (sc : TypedScope) (env : TyEnv) : Expr → Option String
  | .int _ | .bool _ | .str _ => none
  | .place (.var _) | .transfer (.var _) | .copy (.var _) => none
  | .place p | .transfer p | .copy p => (Place.typedOutside sc env p).1
  | .funRef _ => none
  | .callValue t c args =>
    let params := match t with
      | .fn ps _ _ => MojoGrimoire.Check.fnParamList ps
      | _ => []
    Expr.typedOutside sc env c <|> Expr.listTypedOutside sc env args params
  | .call f args =>
    let sig := if (env.lookup f).isSome then none else (callSig sc.prog f).toOption
    let receiver := if MojoGrimoire.Check.stringLiteralCall f then Ty.str "" else .string
    let member := (MojoGrimoire.Check.stringMethod f).bind (sc.memberOutside (some receiver) · true)
    member <|> env.rangeCallOutside sc.prog f args <|> Expr.listTypedOutside sc env args (sig.elim [] (·.params))
  | .method p m args =>
    (sc.methodOutside env p m args (Place.typedOutside sc env p) (Expr.listTypedOutside sc env args ·) false).1
  | .unary _ a => Expr.typedOutside sc env a
  | .binary _ a b => Expr.typedOutside sc env a <|> Expr.typedOutside sc env b
  | .list _ es | .listInit _ es => Expr.listTypedOutside sc env es
  | .withDrops e _ _ _ | .temp _ e => Expr.typedOutside sc env e

/-- Walk the expressions and their matching parameters in source order. -/
def Expr.listTypedOutside (sc : TypedScope) (env : TyEnv) (es : List Expr)
    (params : List Param := []) : Option String :=
  match es with
  | [] => none
  | e :: es => Expr.typedOutside sc env e <|> env.rangeArgOutside sc.prog params.head? e <|>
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
    foundTyped k (Expr.typedOutside sc env (inferCond sc.prog env c))
    let k' ← Stmt.blockTypedOutside sc env (k + 1) a
    pure (← Stmt.blockTypedOutside sc env k' b, env)
  | .whileLoop c body => do
    foundTyped k (Expr.typedOutside sc env (inferCond sc.prog env c))
    pure (← Stmt.blockTypedOutside sc env (k + 1) body, env)
  | st => do
    let (st', env') := inferStmt sc.prog sc.result sc.out env st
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
    let (source, t) := inferExpr sc.prog env .unknown source
    let storage := t.getD .unknown
    unless (storage matches .list _ | .listIter ..) || (rangeType? storage).isSome ||
        storage == invalidRangeResult do throw (k, .loopHeader)
    unless env.coveredBinding sc.prog b source storage do throw (k, .expression outsideBinding)
    let inner := (env.forLoop sc.prog x source storage (env.refResult sc.prog source) b).inner
    foundTyped k (Expr.typedOutside sc env source)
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
  let fd := FunDecl.unshadow (d.owner.elim fd (FunDecl.withSelf · fd))
  let (result, out, env) := FunDecl.inferStart resolved fd
  let env := { env with invalidRange := some invalidRangeResult }
  match Stmt.blockTypedOutside ⟨prog, result, out⟩ env 0 fd.body with
  | .error (k, reason) => some (lines.getD k 0, reason)
  | .ok _ => none

/-- The first construct outside the subset that the types find in the
program `raw`, as parsed, in the order
of its file: `bodies` gives each function, method, initializer and
destructor in that order, as declared, with the lines of its
statements. -/
def typedOutsideSubset (raw : Program)
    (bodies : List (Declared × List Nat)) : Option (Nat × TypedExclusion) :=
  let prog := supplyComparisons (supplyTraitMethods (renameOverloads (unshadow (resolveSelf (markHidden raw)))))
  let resolved := MojoGrimoire.Check.resolvedInOrder prog
  bodies.findSome? fun (d, lines) => d.typedOutside raw prog resolved lines

end MojoGrimoire.Parse
