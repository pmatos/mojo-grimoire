import MojoGrimoire.Check.Traits
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Resolve

/-!
The resolution of signatures: what Mojo reports as it resolves a struct's
declaration, a free function's signature or a method's, before any body
that uses them is checked further.

Mojo resolves each free function's signature and each struct's
declaration in the order of the declarations, and each method's with its
struct's members once the free functions are checked. A body that calls a
function or a method, by name, by an operator or by a subscript, makes
Mojo resolve its signature there, and an error in that signature is
reported at that use, before the rest of the body (#231). A method's lookup resolves its struct's declaration first.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The struct that the elements of a list or an array of type `t` lead
to, under any number of lists and arrays; none for any other type. -/
def containerStruct : Ty → Option Name
  | .list u | .array u _ => match elemBase u with
    | .struct v => some v
    | _ => none
  | _ => none

/-- Whether `t` is a list or an array whose elements are lists or arrays
too. -/
def nestedContainer : Ty → Bool
  | .list (.list _) | .list (.array _ _) | .array (.list _) _ | .array (.array _ _) _ => true
  | _ => false

/-- Resolves the declaration of the struct `s`, as the compiler's first
pass does at its place in the source, or earlier, when a struct resolved
before it (#358), or a free function's signature before it (#359), reaches
it. `started` holds the structs resolved or being
resolved, and `stack` those being resolved, innermost first. It gives
`started` with the structs resolved.

Its conformances are checked first (`checkConformances`). Once its
fields have distinct names and no method has a field's name
(`checkFieldNames`), a `TrivialRegisterPassable` struct with a destructor
is rejected (`checkTrivialDestructor`, #217). The rest of the struct's
declaration is checked next (`checkFieldDecls`): its destructor, then
each of its initializers, in the order they are declared, which the
compiler resolves here too, even when another struct resolves this one
early, and then its field types (#882). Then, field by
field, a field that is a list or an array of a struct leads to that
struct, which is resolved now if it is not yet. A struct that declares no
destructor (`declaresDestructor`) gets one synthesized, which needs each
such field's type to be `Deinitable`: when its struct is still being
resolved, the field closes
a cycle, and is rejected there when it lies on a cycle that the fixed
compiler rejects (`rejectedCycle`); one whose cycles all have a field
through a list is accepted (D-0006). A struct that declares a destructor
goes on only through a field of lists or arrays of lists or
arrays, and is never rejected so. A field of a struct type leads nowhere
here. After resolving the fields, no initializer may repeat the one
that `@fieldwise_init` synthesizes (`repeatedFieldwise`, #449, #757). A
`TrivialRegisterPassable` struct with a field that is not register-passable
(`trivialMisfit`) gets no synthesized initializer, so the misfit is
`traitConformance` (#217). Lastly, a field named `copy` of a struct that a trait gives the
method `copy` clashes with it, `duplicate` (`checkCopyField`), which the
compiler reports at the end of the declaration, before its other methods'
signatures and every body. The fuel, one more than the program's structs,
never runs out, since each call resolves a struct not started yet; if it
did, the struct would be rejected, never accepted unchecked. -/
def resolveStruct (prog : Program) :
    Nat → List Name → List Name → Name → Except Rejection (List Name)
  | 0, _, _, s => throw ⟨s, .recursiveStruct s⟩
  | fuel + 1, stack, started, s =>
    if started.contains s then pure started else
    match findStruct prog s with
    | none => pure started
    | some sd => do
      (checkConformances sd).mapError (⟨s, ·⟩)
      (checkTrivialDestructor sd).mapError (⟨s, ·⟩)
      (checkFieldDecls prog sd).mapError (⟨s, ·⟩)
      let synthesized := !declaresDestructor sd
      let mut started := s :: started
      for (_, t) in sd.fields do
        let some v := containerStruct t | continue
        unless synthesized || nestedContainer t do continue
        if !started.contains v then
          started ← resolveStruct prog fuel (s :: stack) started v
        else if synthesized && (s :: stack).contains v && rejectedCycle prog s t then
          throw ⟨s, .recursiveStruct s⟩
      let misfit := trivialMisfit prog sd
      if repeatedFieldwise sd && !misfit then throw ⟨s, .duplicate "__init__"⟩
      if misfit then throw ⟨s, .traitConformance s trivialTrait⟩
      (checkCopyField sd).mapError (⟨s, ·⟩)
      pure started

/-- The struct whose declaration the parameter `q` resolves at its
function's place: a list or an array of a struct, under any number of lists
and arrays, resolves that struct (`containerStruct`). A `mut`, `var` or
`ref` parameter resolves it only through a list or an array of lists or
arrays (`nestedContainer`): `mut x: List[Pair]` resolves nothing, and
`mut x: List[List[Pair]]` resolves `Pair`, as Mojo does (#359). -/
def paramStruct (q : Param) : Option Name :=
  match q.conv with
  | .mutable | .owned | .ref => if nestedContainer q.ty then containerStruct q.ty else none
  | _ => containerStruct q.ty

/-- Resolves the declaration of the struct that a signature reaches, if
any, now (`resolveStruct`), as a struct that starts its own resolution. -/
def resolveReached (prog : Program) (started : List Name) :
    Option Name → Except Rejection (List Name)
  | some v => resolveStruct prog (prog.structs.length + 1) [] started v
  | none => pure started

/-- Checks the conformances (`checkConformances`) of the structs `ss`, in
order: Mojo checks a struct's conformances wherever a free function's
signature names it, itself or as its elements, under any convention, before
the rest of that parameter, while its fields wait for the struct's
declaration (#435). A method's signature does not at its declaration, but
does where a body first looks the method up, and an initializer's does,
which the model does not yet do (#951, #873). -/
def resolveConformances (prog : Program) : List Name → Except Rejection Unit
  | [] => pure ()
  | s :: ss => do
    if let some sd := findStruct prog s then (checkConformances sd).mapError (⟨s, ·⟩)
    resolveConformances prog ss

/-- Resolves the structs whose declarations the parameters `qs` reach, one
parameter after the other, as Mojo does: each parameter's type must be
declarable, then the structs that it names have their conformances checked
(`resolveConformances`), then its convention is not `deinit`, which only a method's
`self` may have, then the struct that it reaches (`paramStruct`) is
resolved now (`resolveReached`), and then its name is not one of the names
`seen` before it. So `def g(deinit x: Nope)` is an unknown type,
`def g(x: Int, x: Int, y: Nope)` a duplicate, and both
`def g(x: List[Pair], deinit y: Int)` and `def g(x: Int, x: List[Pair])`
are `Pair`'s error. The errors of the signature itself are at `who`. -/
def resolveParams (prog : Program) (who : Name) (seen started : List Name) :
    List Param → Except Rejection (List Name)
  | [] => pure started
  | q :: qs => do
    unless validTy prog q.ty do throw ⟨who, typeError prog q.ty⟩
    resolveConformances prog (tyStructs q.ty)
    if q.conv == .deinit then throw ⟨who, .invalidConvention who⟩
    let started ← resolveReached prog started (paramStruct q)
    if seen.contains q.name then throw ⟨who, .duplicate q.name⟩
    resolveParams prog who (q.name :: seen) started qs

/-- Resolves the structs whose declarations a free function's signature
reaches, at the function's place among the declarations: each parameter in
order (`resolveParams`), then the result, whose structs have their
conformances checked (`resolveConformances`) and which resolves the struct
that a list or an array of it reaches at any depth (`containerStruct`). A
parameter or a result of the struct's own type resolves nothing of its
declaration, nor does a type in the body (#359). -/
def resolveSignature (prog : Program) (started : List Name) (fd : FunDecl) :
    Except Rejection (List Name) := do
  let started ← resolveParams prog fd.name [] started fd.params
  unless fd.result == .noneType || validTy prog fd.result do
    throw ⟨fd.name, typeError prog fd.result⟩
  resolveConformances prog (tyStructs fd.result)
  resolveReached prog started (containerStruct fd.result)

/-- Rejects, when `byValue` holds, an origin among `os` that names a `var`
parameter of a type used by value (`byValueIn`): the compiler reports it
("cannot return 'a's origin, because it has RegisterPassable type",
`escapingReference`) once every name of the origin resolves (#888). -/
def ownedByValue (prog : Program) (fd : FunDecl) (byValue : Thunk Bool) (os : List Name) :
    Except CheckError Unit :=
  if os.any (fun o => fd.params.any fun p => p.name == o && p.conv == .owned && byValueIn prog p.ty)
    && byValue.get then throw (.escapingReference fd.name) else pure ()

/-- Rejects a function whose origin is not made of its parameters passed
`read`, `mut`, `ref` or `var` (`ownedByValue`, #888). A reference of type
`None` is declared as any other, and its body rejected (#835).
When `byValue` holds, a `read` parameter of a type used by value
(`byValueIn`), such as `Int`, `Bool` or a `TrivialRegisterPassable` struct,
has no memory origin (`escapingReference`), which the compiler finds as it
resolves the origin's names in order, once it has resolved the types of the
parameters and the result, and before the conventions (#225). -/
def checkOrigin (prog : Program) (fd : FunDecl) (byValue : Thunk Bool) : Except CheckError Unit := do
  let some os := fd.origin | pure ()
  let prms ← os.mapM fun o => do
    let some prm := fd.params.find? (·.name == o) | throw (.invalidOrigin fd.name)
    if prm.conv == .read && byValueIn prog prm.ty && byValue.get then throw (.escapingReference fd.name)
    pure prm
  ownedByValue prog fd byValue os
  unless prms.all fun prm => prm.conv == .read || prm.conv == .mutable || prm.conv == .ref ||
      prm.conv == .owned do
    throw (.invalidOrigin fd.name)

/-- Checks the names `os` of the origin of the function `fd` in their
order, as `checkOrigin` does first: each names a parameter, and, when
`byValue` holds, not a `read` one used by value (`escapingReference`). -/
def originNames (prog : Program) (fd : FunDecl) (byValue : Thunk Bool) :
    List Name → Except CheckError Unit
  | [] => pure ()
  | o :: os => do
    let some prm := fd.params.find? (·.name == o) | throw (.invalidOrigin fd.name)
    if prm.conv == .read && byValueIn prog prm.ty && byValue.get then
      throw (.escapingReference fd.name)
    originNames prog fd byValue os

/-- Checks the signature of the method `fd` of the struct `s`, in the
order Mojo resolves it: its parameters one at a time (`memberParams`),
their names and types and its result (`checkSignature`), then the names of its origin (`originNames`), where a
`read` `Int` or `Bool` is rejected when `byValue` holds, and then a `var`
one (`ownedByValue`), then its `self`
(`checkMethodShape`), and last an operator method's operand count and
in-place result (`operatorMisfit`). So a parameter of no type comes before the
missing `self` of `def other(a: Nope)`, and an origin on a `read` `Int`
before the missing `self` or the wrong number of operands (#231). -/
def methodSignature (prog : Program) (s : Name) (fd : FunDecl) (byValue : Thunk Bool) :
    Except CheckError Unit := do
  memberParams prog s fd.name true [] fd.params
  checkSignature prog fd
  originNames prog fd byValue (fd.origin.getD [])
  ownedByValue prog fd byValue (fd.origin.getD [])
  checkMethodShape s fd
  if let some err := operatorMisfit fd then throw err

/-- The structs whose declarations the declarations resolve in their order
(`resolveSignature`, `resolveStruct`), from `started`, up to the first
declaration whose resolution fails: what Mojo has resolved, as far as the
declarations tell, before a body that uses a struct declared later. A
declaration after that body may be counted too, which the body does not
see resolved (#231). -/
def resolvedFrom (prog : Program) : List Decl → List Name → List Name
  | [], started => started
  | .func i :: ds, started =>
    match prog.funs[i]?.map (resolveSignature prog started) with
    | some (.ok next) => resolvedFrom prog ds next
    | some (.error _) => started
    | none => resolvedFrom prog ds started
  | .struct i _ :: ds, started =>
    match prog.structs[i]?.map fun sd => resolveReached prog started (some sd.name) with
    | some (.ok next) => resolvedFrom prog ds next
    | some (.error _) => started
    | none => resolvedFrom prog ds started

/-- The structs that the declarations resolve in their order, up to the
first that fails (`resolvedFrom`). A use resolves no struct among them
again: Mojo resolved it at its place, and a cycle closes where that
resolution started, so `struct B: var as_: Array[A, 1]` declared first
resolves `A` through `B` (#231). -/
def resolvedInOrder (prog : Program) : List Name :=
  resolvedFrom prog prog.declOrder []

/-- What Mojo reports where a body first looks up the method `fd` of the
struct `s`: it resolves the struct's declaration (`resolveStruct`), unless
the declarations resolved it already (`resolved`, which callers pass as
the program's `resolvedInOrder`, #880), and then the
method's signature as at its declaration (`methodSignature`), with a
`read` `Int` or `Bool` in its origin rejected. Looking one method up
resolves no other method of the struct (#231). -/
def methodResolution (prog : Program) (resolved : List Name) (s : Name) (fd : FunDecl) :
    Except CheckError Unit := do
  let _ ← (resolveStruct prog (prog.structs.length + 1) [] resolved s).mapError (·.error)
  methodSignature prog s fd (Thunk.pure true)

/-- What Mojo reports where a body first calls the free function `fd`: what
it reports at the function's own place before its body, its name, its
`out` parameters, its signature, with the structs that a list or an array
in it reaches and the declarations have not resolved (`resolveSignature`,
`resolved`, as in `methodResolution`), and its conventions, and then the names of its origin,
where a `read` `Int` or `Bool` is rejected (`originNames`), and then a
`var` one (`ownedByValue`). The rest of the origin, the conventions, is
checked with the function's body (#231). -/
def funResolution (prog : Program) (resolved : List Name) (fd : FunDecl) :
    Except CheckError Unit := do
  checkFunctionName fd
  checkOuts fd.name fd.params
  let _ ← (resolveSignature prog resolved fd).mapError (·.error)
  checkConventions fd.name fd.params
  checkSignature prog fd
  originNames prog fd (Thunk.pure true) (fd.origin.getD [])
  ownedByValue prog fd (Thunk.pure true) (fd.origin.getD [])

/-- What Mojo reports as it resolves the callee of a call of `f` where a
body calls it: the free function `f` (`funResolution`), or the method that
the callee `f` names, which an operator or a subscript calls
(`methodResolution`). A struct's initializer is resolved with its struct,
and a name of no declaration resolves nothing. -/
def calleeResolution (prog : Program) (resolved : List Name) (f : Name) : Except CheckError Unit :=
  if (findStruct prog f).isSome then pure () else
  match findFun prog f, calleeMethod f with
  | some fd, _ => funResolution prog resolved fd
  | none, some (s, m, _) => match (findStruct prog s).bind (findMethod · m) with
    | some fd => methodResolution prog resolved s fd
    | none => pure ()
  | none, none => pure ()

/-- Whether the callee `f` is the getter or the setter of a subscript. -/
def subscriptCallee (f : Name) : Bool :=
  match calleeMethod f with
  | some (_, m, _) => m == "__getitem__" || m == "__setitem__"
  | none => false

/-- Whether a call of `f` resolves its callee before it types its
arguments: a free function or a method called by name, and the getter or
the setter of a subscript. An operator's method, and the `__call__` of a
value called, are resolved once the operands are typed
(`lateResolution`), as `-zz + u` reports `zz` first, and so are they
called by name, `S.__add__(s, zz)`, since the call does not record how it
was written; the compiler resolves those first (#859). -/
def resolvedEarly (f : Name) : Bool :=
  match calleeMethod f with
  | some (_, m, _) => (operatorArity m).isNone && m != "__call__"
  | none => true

/-- Rejects a call of `f` whose callee is resolved before its arguments
are typed (`resolvedEarly`) and whose resolution fails
(`calleeResolution`), unless a variable in scope of that name hides it.
The receiver of a subscript, which `recv` types, comes before the
resolution of its getter or its setter, which Mojo looks up on the
receiver's type: `xs[zz][0]` reports `zz` first (#231). The structs
resolved in declaration order are the state's (`State.resolved`). -/
def resolveCallee (prog : Program) (f : Name) (recv : CheckM Unit := pure ()) : CheckM Unit := do
  if resolvedEarly f && (← findVar f).isNone then
    if let .error err := calleeResolution prog (← get).resolved f then
      (if subscriptCallee f then inTypePhase recv else pure ()) >>= fun _ => throw err

/-- The error of the resolution of the callee of a call of `f` that an
operator makes (`calleeResolution`), which the call reports once its
operands are typed, as it reports another number of arguments than the
callee takes; none for a callee resolved before (`resolvedEarly`). -/
def lateResolution (prog : Program) (resolved : List Name) (f : Name) : Option CheckError :=
  if resolvedEarly f then none else
  match calleeResolution prog resolved f with
  | .error err => some err
  | .ok _ => none

/-- The error of the method `m` of a value of type `t`, a struct, that Mojo
reports as it looks the method up (`methodResolution`): an operator method
that takes another number of operands than its operator, for one. -/
def structMisfit (prog : Program) (resolved : List Name) (t : Ty) (m : Name) : Option CheckError :=
  match t with
  | .struct s => match (findStruct prog s).bind (findMethod · m) with
    | some fd => match methodResolution prog resolved s fd with
      | .error err => some err
      | .ok _ => none
    | none => none
  | _ => none

/-- Looking up a method from the structs resolved in declaration order
(`resolvedInOrder`) is what the lookup was when it found them again at
each use (#880). -/
theorem methodResolution_inOrder (prog : Program) (s : Name) (fd : FunDecl) :
    methodResolution prog (resolvedInOrder prog) s fd = (do
      let _ ← (resolveStruct prog (prog.structs.length + 1) [] (resolvedFrom prog prog.declOrder [])
        s).mapError (·.error)
      methodSignature prog s fd (Thunk.pure true)) := rfl

/-- Resolving a free function from the structs resolved in declaration
order (`resolvedInOrder`) is what it was when it found them again at each
use (#880). -/
theorem funResolution_inOrder (prog : Program) (fd : FunDecl) :
    funResolution prog (resolvedInOrder prog) fd = (do
      checkFunctionName fd
      checkOuts fd.name fd.params
      let _ ← (resolveSignature prog (resolvedFrom prog prog.declOrder []) fd).mapError (·.error)
      checkConventions fd.name fd.params
      checkSignature prog fd
      originNames prog fd (Thunk.pure true) (fd.origin.getD [])
      ownedByValue prog fd (Thunk.pure true) (fd.origin.getD [])) := rfl

end MojoGrimoire.Check
