import MojoGrimoire.Core.Closure
import MojoGrimoire.Core.Quick.Lookup
import MojoGrimoire.Check.Shape
import MojoGrimoire.Check.DeclaredOrigins
import MojoGrimoire.Check.Quick.FreeFunctions
import MojoGrimoire.Check.Traits
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Check.Decorators
import MojoGrimoire.Check.ErrorTypes
import MojoGrimoire.Core.Closure

/-!
The resolution of signatures: what Mojo reports as it resolves a struct's
declaration, a free function's signature or a method's, before any body
that uses them.

Mojo resolves each free function's signature and each struct's
declaration by first declaration of each name, and each method's with its
struct's members once the free functions are checked. A body that calls a
function or a method, by name, by an operator or by a subscript, makes
Mojo resolve its signature there, and an error in that signature is
reported at that use, before the rest of the body. A method's lookup resolves its struct's declaration first.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Resolves the declaration of the struct that a signature reaches, if
any, now (`resolveRoot`), as a struct that starts its own resolution. -/
def resolveReached (prog : Program) (started : List Name) :
    Option Name → Except Rejection (List Name)
  | some v => resolveRoot prog (prog.structs.length + 1) started v
  | none => pure started

/-- Resolves the structs that a signature reaches through the arguments of
the type `t` of a parameter or a result (`argumentStructs`). -/
def resolveArguments (prog : Program) (started : List Name) (t : Ty) : Except Rejection (List Name) :=
  (argumentStructs prog (prog.structs.length + 1) t).foldlM (resolveReached prog · <| some ·) started

/-- Checks the conformances (`checkConformances`) of the structs `ss`, in
order: Mojo checks a struct's conformances wherever a free function's
signature names it, itself or as its elements, under any convention, before
the rest of that parameter, while its fields wait for the struct's
declaration (#435). A method's signature does not at its declaration, but
does where a body first looks the method up, and an initializer's does
(`MojoGrimoire.Check.resolveMethod`, `MojoGrimoire.Check.resolveContents`). -/
def resolveConformances (prog : Program) : List Name → Except Rejection Unit
  | [] => pure ()
  | s :: ss => do
    if let some sd := findStruct prog s then (checkConformances prog sd).mapError (⟨s, ·⟩)
    resolveConformances prog ss

/-- Resolves the structs whose declarations the parameters `qs` reach, one
parameter after the other, as Mojo does: each parameter's type must be
declarable, then the structs that it names have their conformances checked
(`resolveConformances`), then its convention is not `deinit`, which only a method's
receiver may have, then the struct that it reaches (`paramStruct`) is
resolved now (`resolveReached`), and so are those among the arguments of its
type, unless it is `mut` or `ref` (`resolveArguments`), and then its name is not one of the names
`seen` before it. So `def g(deinit x: Nope)` is an unknown type,
`def g(x: Int, x: Int, y: Nope)` a duplicate, and both
`def g(x: List[Pair], deinit y: Int)` and `def g(x: Int, x: List[Pair])`
are `Pair`'s error. The errors of the signature itself are at `who`. -/
def resolveParams (prog : Program) (who : Name) (seen started : List Name) :
    List Param → Except Rejection (List Name)
  | [] => pure started
  | q :: qs => do
    unless validParam prog q || onlyUnproven prog q.ty do throw ⟨who, typeError prog q.ty⟩
    resolveConformances prog (tyStructs q.ty)
    if q.conv == .deinit && !endsArgument who then throw ⟨who, .invalidConvention who⟩
    let started ← resolveReached prog started (paramStruct q)
    let started ← if q.conv matches .mutable | .ref then pure started else resolveArguments prog started q.ty
    if seen.contains q.name then throw ⟨who, .duplicate q.name⟩
    resolveParams prog who (q.name :: seen) started qs

/-- Checks the names `os` of the origin of the function `fd` in their
order, as `checkOrigin` does first: each names a parameter, and, when
`byValue` holds, not a `read` one used by value (`escapingReference`). -/
def originNames (prog : Program) (fd : FunDecl) (byValue : Thunk Bool) :
    List Name → Except CheckError Unit
  | [] => pure ()
  | o :: os => do
    if untrackedResults.contains o then return ← originNames prog fd byValue os
    let some prm := fd.params.find? (·.name == o) | throw (originNameError prog fd o)
    if prm.conv == .read && byValueIn prog prm.ty && byValue.get then
      partsPresent prog fd
      throw (.escapingReference fd.name)
    originNames prog fd byValue os

/-- Resolves the structs whose declarations a free function's signature
reaches, at the function's place among the declarations: each parameter in
order (`resolveParams`), then the result, whose structs have their
conformances checked (`resolveConformances`) and which resolves the struct
that a list or an array of it reaches at any depth (`containerStruct`), or
those among its type's arguments (`resolveArguments`). A
parameter or a result of the struct's own type resolves nothing of its
declaration, nor does a type in the body (#359). A decorator that does not fit is found after
the names of the origin (#1595), which are parameters of the function as `written`: those of `fd`
may be resolved already. -/
def resolveSignature (prog : Program) (started : List Name) (fd : FunDecl) (written := fd) :
    Except Rejection (List Name) := do
  (checkParamOrder fd).mapError (⟨fd.name, ·⟩)
  let started ← resolveParams prog fd.name [] started fd.params
  if let some t := invalidError? prog fd then throw ⟨fd.name, typeError prog t⟩
  unless validResult prog fd || onlyUnproven prog fd.result do
    throw ⟨fd.name, typeError prog fd.result⟩
  if leavesOrigin fd.result then throw ⟨fd.name, .invalidType fd.result⟩
  let started ← resolveArguments prog started fd.result
  if isView fd.result && fd.origin.isNone then throw ⟨fd.name, .invalidType fd.result⟩
  resolveConformances prog (tyStructs fd.result)
  let started ← resolveReached prog started (containerStruct fd.result)
  (provenTypes prog (fd.params.map (·.ty) ++ [fd.result])).mapError (⟨fd.name, ·⟩)
  if let .error wrong := decoratorErrors prog .function fd.name then
    (originNames prog written (.pure true) fd.originNames).mapError (⟨fd.name, ·⟩)
    throw ⟨fd.name, wrong⟩
  pure started

/-- Checks the signature of the method `fd` of the struct `s`, in the
order Mojo resolves it: the order inside function types, the parameters (`memberParams`),
then the signature (`checkSignature`), then the names of its origin
(`originNames`), where a `read` of a type used by value is rejected when `byValue`
holds, and then other register-passable origins (`registerOrigins`), then the
decorators that the language knows (`decoratorErrors`), its receiver
(`checkMethodShape`), an operator method's operand count and result
requirement (`checkOperator`), and last that only an in-place operator is
static (#2047). So `def other(a: Nope)` reports the
unknown type before any receiver error, and an origin on a `read` `Int`
comes before a missing receiver or the wrong number of operands (#231). -/
def methodHead (prog : Program) (s : Name) (fd : FunDecl) (byValue : Thunk Bool) :
    Except CheckError Unit := do
  checkParamOrder fd
  memberParams prog s fd.name [] fd.params
  checkSignature prog fd (isAppliedName s)
  refsPresent prog (s ++ "." ++ fd.name) fd
  originNames prog fd byValue fd.originNames
  registerOrigins prog (s ++ "." ++ fd.name) fd byValue fd.originNames
  decoratorErrors prog (if isClosureName s then .function else .method) (s ++ "." ++ fd.name)
  let static := (findStruct prog s).any (·.statics.contains fd.name)
  checkMethodShape s fd static
  checkOperator prog s fd
  if static && methodOnlyOperator fd.name then throw (.invalidDecorator "staticmethod")

/-- Checks the method `fd` of the struct `s` as `methodHead` does, and that the
language knows its decorators, an error after those of its body. -/
def methodSignature (prog : Program) (s : Name) (fd : FunDecl) (byValue : Thunk Bool) :
    Except CheckError Unit := do
  methodHead prog s fd byValue
  unknownDecorators prog .method (s ++ "." ++ fd.name)

/-- Resolves the declaration `d` at its place among the declarations, from
the structs `started` resolved before it: a free function's signature
(`resolveSignature`), or a struct's own declaration (`resolveReached`).
The type phase (`checkTypes`) and `resolvedFrom` both take this step, so
the structs that they resolve cannot drift apart (#956). -/
def resolveDecl (prog : Program) (started : List Name) : Decl → Except Rejection (List Name)
  | .func i => match prog.funs[i]? with
    | some fd => resolveSignature prog started fd
    | none => pure started
  | .struct i _ => match prog.structs[i]? with
    | some sd => resolveReached prog started (some sd.name)
    | none => pure started

/-- The structs whose declarations the declarations resolve in their order
(`resolveDecl`), from `started`, up to the first
declaration whose resolution fails, and whether none fails: what Mojo has resolved, as far as the
declarations tell, before a body that uses a struct declared later. A
declaration after that body may be counted too, which the body does not
see resolved (#231). -/
def resolvedFrom (prog : Program) : List Decl → List Name → List Name × Bool
  | [], started => (started, true)
  | d :: ds, started =>
    match resolveDecl prog started d with
    | .ok next => resolvedFrom prog ds next
    | .error _ => (started, false)

/-- The structs that the declarations resolve in their order, up to the
first that fails (`resolvedFrom`). A use resolves no struct among them
again: Mojo resolved it at its place, and a cycle closes where that
resolution started, so `struct B: var as_: Array[A, 1]` declared first
resolves `A` through `B` (#231). -/
def startedInOrder (prog : Program) : List Name :=
  (resolvedFrom prog (typeOrder prog) []).1

/-- Lookup resolves the struct unless already resolved (#880), then the
method's signature, rejecting register-passable origins unless passed by
`ref` (#225). A malformed repeat of that name resolves here too
(#215, #1128). Other names wait (#231). -/
def methodResolution (prog : Program) (resolved : List Name) (s : Name) (fd : FunDecl) :
    Except CheckError Unit := do
  let _ ← (resolveRoot prog (prog.structs.length + 1) resolved s).mapError (·.error)
  methodHead prog s fd (Thunk.pure true)
  if let some other := malformedRepeat prog s fd.name then
    methodHead prog s other (Thunk.pure true)

/-- What Mojo reports where a body first calls the free function `fd`: what
it reports at the function's own place before its body, its name, its
`out` parameters, its signature, with the structs that a list or an array
in it reaches and the declarations have not resolved (`resolveSignature`,
`resolved`, as in `methodResolution`), and its conventions, and then the names of its origin,
where a `read` of a type used by value is rejected (`originNames`), and then other
register-passable origins (`registerOrigins`). The rest of the origin, the conventions, is
checked with the function's body (#231). -/
def funResolution (prog : Program) (resolved : List Name) (fd : FunDecl) :
    Except CheckError Unit := do
  checkFunctionName fd
  checkOuts fd.name fd.params
  let _ ← (resolveSignature prog resolved fd).mapError (·.error)
  checkConventions fd.name fd.params
  checkSignature prog fd
  refsPresent prog fd.name fd
  originNames prog fd (Thunk.pure true) fd.originNames
  registerOrigins prog fd.name fd (Thunk.pure true) fd.originNames
  checkSpecialFunction fd

/-- What Mojo reports as it resolves the callee of a call of `f` where a
body calls it: every overload of a free function (`namedFuns`,
`funResolution`), or the method that the callee `f` names, which an
operator or a subscript calls
(`methodResolution`). A struct's initializer is resolved with its struct,
and a name of no declaration resolves nothing. -/
def calleeResolution (prog : Program) (resolved : List Name) (f : Name) : Except CheckError Unit :=
  if (calleeStruct prog f).isSome then pure () else
  match calleeMethod f with
  | none => (namedFuns prog (calleeName f)).forM (funResolution prog resolved)
  | some (s, m, _) => match (findStruct prog s).bind (findMethod · m) with
    | some fd => methodResolution prog resolved (heldStruct s) fd
    | none => pure ()

/-- The methods of the structs of the program, each with the name of its struct. -/
def declaredMethods (prog : Program) : List (Name × FunDecl) :=
  prog.structs.flatMap fun sd => sd.methods.map (sd.name, ·)

/-- The names of the callees that the program declares: its functions and its
methods. -/
def declaredCallees (prog : Program) : List Name :=
  prog.funs.map (·.name) ++ (declaredMethods prog).map fun (s, fd) => methodCallee s fd.name

/-- What the callees of the program resolve to in a body: each from the structs
that the declarations resolve in their order (`startedInOrder`). -/
def resolvedInOrder (prog : Program) : Resolutions :=
  let started := startedInOrder prog
  { started
    callees := .of id (fun f => failure? (calleeResolution prog started f)) (declaredCallees prog)
    methods := .of (fun (s, fd) => (s, fd.name)) (fun (s, fd) => (fd, failure? (methodResolution prog started s fd)))
      (declaredMethods prog) }

/-- What Mojo reports as it resolves the callee of a call of `f`
(`calleeResolution`), known already or found now. -/
def Resolutions.callee (resolved : Resolutions) (prog : Program) (f : Name) : Except CheckError Unit :=
  match resolved.callees.find? f with
  | some err? => outcome err?
  | none => calleeResolution prog resolved.started f

/-- What Mojo reports as it resolves the method `fd` of the struct `s`
(`methodResolution`), known already or found now. -/
def Resolutions.method (resolved : Resolutions) (prog : Program) (s : Name) (fd : FunDecl) : Except CheckError Unit :=
  match resolved.methods.find? (s, fd.name) with
  | some (own, err?) => match sameFun own fd with
    | isTrue _ => outcome err?
    | isFalse _ => methodResolution prog resolved.started s fd
  | none => methodResolution prog resolved.started s fd

/-- Whether the callee `f` is the getter or the setter of a subscript. -/
def subscriptCallee (f : Name) : Bool :=
  match calleeMethod f with
  | some (_, m, _) => (setterFor (baseName m)).isSome || (getterFor (baseName m)).isSome
  | none => false

/-- The operator methods that a call by name looks up before it types the
arguments, as it does any other method (`resolvedEarly`). -/
def namedLookupOperators : List Name :=
  ["__truediv__", "__rtruediv__", "__and__", "__rand__", "__or__", "__ror__", "__xor__",
   "__rxor__", "__lshift__", "__rlshift__", "__rshift__", "__rrshift__", "__rpow__"]

/-- A named call resolves before its arguments, except for `__call__`
and operators that inference calls. Their operands come first, even
for `S.__add__(s, zz)` where the call loses its spelling (#859).
Other operators, such as `__truediv__`, keep named lookup (#215):
inference keeps `zz` alone of `s / zz` when the method's resolution fails
(`MojoGrimoire.Parse.TyEnv.binary`), so that `zz` is still found first. -/
def resolvedEarly (f : Name) : Bool :=
  match calleeMethod f with
  | some (_, m, _) => (inferredOperatorArity m).isNone && m != "__call__" ||
    namedLookupOperators.contains m
  | none => true

/-- Rejects a call of `f` whose callee is resolved before its arguments
are typed (`resolvedEarly`) and whose resolution fails
(`Resolutions.callee`), unless a variable in scope of that name hides it.
The receiver of a subscript, which `recv` types, comes before the
resolution of its getter or its setter, which Mojo looks up on the
receiver's type: `xs[zz][0]` reports `zz` first (#231). The structs
resolved in declaration order are the state's (`State.resolved`). The origins that the callee
gives its struct, `V[origin_of(a)].make(p)`, come first. -/
def resolveCallee (prog : Program) (f : Name) (recv : CheckM Unit := pure ()) : CheckM Unit := do
  if let some (s, _, _) := calleeMethod f then
    unless (heldParts s).2.isEmpty do rejectOriginNames prog (.struct s)
  if resolvedEarly f && (← findVar f).isNone then
    if let .error err := (← get).resolved.callee prog f then
      (if subscriptCallee f then inTypePhase recv else pure ()) >>= fun _ => throw err

/-- The error of the resolution of the callee of a call of `f` that an
operator makes (`calleeResolution`), which the call reports once its
operands are typed, as it reports another number of arguments than the
callee takes; none for a callee resolved before (`resolvedEarly`). -/
def lateResolution (prog : Program) (resolved : Resolutions) (f : Name) : Option CheckError :=
  if resolvedEarly f then none else
  match resolved.callee prog f with
  | .error err => some err
  | .ok _ => none

/-- The error of the method `m` of a value of type `t`, a struct, that Mojo
reports as it looks the method up (`methodResolution`): an operator method
that takes another number of operands than its operator, for one. -/
def structMisfit (prog : Program) (resolved : Resolutions) (t : Ty) (m : Name) : Option CheckError :=
  match t with
  | .struct s => match (findStruct prog s).bind (findMethod · m) with
    | some fd => match resolved.method prog (heldStruct s) fd with
      | .error err => some err
      | .ok _ => none
    | none => none
  | _ => none

/-- What is known of a callee is what resolving it at the use gives (#979). -/
theorem Resolutions.callee_inOrder (prog : Program) (f : Name) :
    (resolvedInOrder prog).callee prog f = calleeResolution prog (startedInOrder prog) f := by
  unfold Resolutions.callee
  split
  · rename_i err? known
    obtain ⟨own, rfl, rfl⟩ := Memo.of_find? _ _ _ _ _ known
    simp
  · rfl

/-- What is known of a method is what resolving it at the use gives (#979). -/
theorem Resolutions.method_inOrder (prog : Program) (s : Name) (fd : FunDecl) :
    (resolvedInOrder prog).method prog s fd = methodResolution prog (startedInOrder prog) s fd := by
  unfold Resolutions.method
  split
  · rename_i own err? known
    split
    · rename_i same _
      subst same
      obtain ⟨⟨s', fd'⟩, key, answer⟩ := Memo.of_find? _ _ _ _ _ known
      simp only [Prod.mk.injEq] at key answer
      obtain ⟨⟨rfl, -⟩, rfl, rfl⟩ := And.intro key answer
      simp
    · rfl
  · rfl

/-- Looking up a method from the structs resolved in declaration order
(`startedInOrder`) is what the lookup was when it found them again at
each use (#880). -/
theorem methodResolution_inOrder (prog : Program) (s : Name) (fd : FunDecl) :
    methodResolution prog (startedInOrder prog) s fd = (do
      let _ ← (resolveRoot prog (prog.structs.length + 1) (resolvedFrom prog (typeOrder prog) []).1
        s).mapError (·.error)
      methodHead prog s fd (Thunk.pure true)
      if let some other := malformedRepeat prog s fd.name then
        methodHead prog s other (Thunk.pure true)) := rfl

/-- Resolving a free function from the structs resolved in declaration
order (`startedInOrder`) is what it was when it found them again at each
use (#880). -/
theorem funResolution_inOrder (prog : Program) (fd : FunDecl) :
    funResolution prog (startedInOrder prog) fd = (do
      checkFunctionName fd
      checkOuts fd.name fd.params
      let _ ← (resolveSignature prog (resolvedFrom prog (typeOrder prog) []).1 fd).mapError (·.error)
      checkConventions fd.name fd.params
      checkSignature prog fd
      refsPresent prog fd.name fd
      originNames prog fd (Thunk.pure true) fd.originNames
      registerOrigins prog fd.name fd (Thunk.pure true) fd.originNames
      checkSpecialFunction fd) := rfl

end MojoGrimoire.Check
