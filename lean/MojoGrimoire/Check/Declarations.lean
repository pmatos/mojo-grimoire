import MojoGrimoire.Check.Env
import MojoGrimoire.Check.Shape

/-!
The checks of declarations that the compiler makes as it resolves them,
before any body: names that must be distinct, a function's signature, and
a struct's fields and initializers, among them two initializers of one
signature (#419), in the order Mojo checks them (#882).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Rejects a list of names that holds a name twice. -/
def checkDistinct : List Name → Except CheckError Unit
  | [] => pure ()
  | x :: xs => if xs.contains x then throw (.duplicate x) else checkDistinct xs

/-- Rejects a struct `sd` with two fields of one name, or with a method
named as one of its fields, `duplicate`, the first of the fields and
then of the methods in their order. -/
def checkFieldNames (sd : StructDecl) : Except CheckError Unit := do
  checkDistinct (sd.fields.map (·.1))
  for fd in sd.methods do
    if (fieldTy sd fd.name).isSome then throw (.duplicate fd.name)

/-- Checks the signature of the function `fd`: its parameters have distinct
names and declarable types, and its result is declarable or `None`. The
compiler resolves `main`'s signature so before it checks its shape. -/
def checkSignature (prog : Program) (fd : FunDecl) : Except CheckError Unit := do
  checkDistinct (fd.params.map (·.name))
  for prm in fd.params do
    unless validTy prog prm.ty do throw (typeError prog prm.ty)
  unless fd.result == .noneType || validTy prog fd.result do throw (typeError prog fd.result)

/-- The kind of the convention `c` that tells two declarations of one name
apart: the compiler takes `imm` and `mut` as one, and `var` and `deinit` as
one. -/
def overloadKind : Conv → Conv
  | .mutable => .read
  | .deinit => .owned
  | c => c

/-- What tells the initializer `fd` from another of its struct: the type
and the kind of the convention of each of its parameters but the `out`
ones, which are its result. -/
def initSignature (fd : FunDecl) : List (Ty × Conv) :=
  (fd.params.filter (·.conv != .out)).map fun p => (p.ty, overloadKind p.conv)

/-- Rejects the struct `sd` when one of its conformances is not a trait of
the standard library's prelude (`preludeTraits`): the compiler reports
"use of unknown declaration", `unknownVariable`, at the struct's
declaration (#435). -/
def checkConformances (sd : StructDecl) : Except CheckError Unit :=
  for c in sd.conformances do
    unless preludeTraits.contains c do throw (.unknownVariable c)

/-- Checks the parameters `qs` of the initializer `fn` one after the
other, as Mojo resolves them: each one's type is declarable, then its
convention is not `deinit`, then its name is not one of the names `seen`
before it. So `(out self, x: Int, x: Int, deinit y: Int)` repeats `x`, and
`(out self, deinit x: Nope)` names an unknown type (#882). -/
def initParams (prog : Program) (fn : Name) : List Name → List Param → Except CheckError Unit
  | _, [] => pure ()
  | seen, q :: qs => do
    unless validTy prog q.ty do throw (typeError prog q.ty)
    if q.conv == .deinit then throw (.invalidConvention fn)
    if seen.contains q.name then throw (.duplicate q.name)
    initParams prog fn (q.name :: seen) qs

/-- Checks the initializers `fds` of the struct `s`, in the order they are
declared, each whole before the next: its receiver and result
(`initReceiver`), at most one `out` parameter, its parameters
(`initParams`), and then that its signature repeats none of the earlier
ones, `sigs` (`initSignature`), which Mojo rejects as a redefinition,
`duplicate`, at the second, whatever the parameter names and the results
(#419). The earlier ones passed every check, so a repeat is of two
initializers that Mojo accepts alone (#882). -/
def checkInits (prog : Program) (s : Name) : List (List (Ty × Conv)) → List FunDecl →
    Except CheckError Unit
  | _, [] => pure ()
  | sigs, fd :: fds => do
    initReceiver s fd
    checkOuts fd.name fd.params.tail
    initParams prog fd.name [] fd.params
    if sigs.contains (initSignature fd) then throw (.duplicate "__init__")
    checkInits prog s (initSignature fd :: sigs) fds

/-- Checks the initializers of the struct `sd`, the replaced ones and the
last, in the order they are declared (`checkInits`). The destructor
declarations, which the parser keeps beside them for their shapes, are not
initializers and are checked by `checkDeinitDecls`. -/
def checkInitDecls (prog : Program) (sd : StructDecl) : Except CheckError Unit :=
  checkInits prog sd.name [] ((sd.replacedInits ++ sd.init.toList).filter fun fd =>
    fd.name != "__deinit__" && fd.name != "__del__")

/-- Rejects a struct that declares the method `__del__` twice,
`duplicate`. -/
def checkDelCount (sd : StructDecl) : Except CheckError Unit :=
  if (sd.methods.filter (·.name == "__del__")).length > 1 then throw (.duplicate "__del__")
  else pure ()

/-- Checks the declaration of the struct `sd`, as the compiler does when it
resolves it, in its order: its fields have distinct names and no method
has the name of a field, its destructor has the shape of a destructor and
it declares no `__del__` twice (`checkDelCount`), its initializers are checked
(`checkInitDecls`), and then its fields have declarable types. So a
repeated parameter of an initializer comes before an unknown field type,
wherever the field stands (#882), and a destructor's shape before both
(#364). Two methods of one name are not checked here: `checkStruct`
checks them with the struct's members. -/
def checkFieldDecls (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  checkFieldNames sd
  checkDeinitDecls sd.name sd.deinitDecls
  checkDelCount sd
  checkInitDecls prog sd
  for (_, t) in sd.fields do
    unless validTy prog t do throw (typeError prog t)

/-- Rejects a struct whose values a trait gives the method `copy` and that
has a field named `copy`: the compiler reports "invalid redefinition of
'copy'" where it resolves the struct, whether or not a value copies
anything. `Copyable`, `ImplicitlyCopyable` and `TrivialRegisterPassable`
give it, and `Movable` alone does not: a field named `copy` of such a
struct is the field that `p.copy()` calls, and has no `__call__` (#429). -/
def checkCopyField (sd : StructDecl) : Except CheckError Unit :=
  if sd.copying != .none && (fieldTy sd "copy").isSome then throw (.duplicate "copy")
  else pure ()

end MojoGrimoire.Check
