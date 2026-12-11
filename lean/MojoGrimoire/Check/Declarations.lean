import MojoGrimoire.Check.Env
import MojoGrimoire.Check.Shape

/-!
The checks of declarations that the compiler makes as it resolves them,
before any body: names that must be distinct, a function's signature, and
a struct's fields and initializers, among them two initializers of one
signature (#419).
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

/-- Whether the struct `sd` declares two initializers of one signature that
the compiler accepts alone, which it rejects as a redefinition, whatever
the parameter names and the results (#419). -/
def repeatedInit (prog : Program) (sd : StructDecl) : Bool :=
  let inits := (sd.replacedInits ++ sd.init.toList).filter fun fd =>
    fd.name == "__init__" && (checkInitShape sd.name fd matches .ok _) &&
      (checkSignature prog fd matches .ok _)
  !decide ((inits.map initSignature).Nodup)

/-- Rejects the struct `sd` when one of its conformances is not a trait of
the standard library's prelude (`preludeTraits`): the compiler reports
"use of unknown declaration", `unknownVariable`, at the struct's
declaration (#435). -/
def checkConformances (sd : StructDecl) : Except CheckError Unit :=
  for c in sd.conformances do
    unless preludeTraits.contains c do throw (.unknownVariable c)

/-- Checks the fields of the struct `sd`, as the compiler does when it
resolves the struct's declaration: they have distinct names, no method has
the name of a field, its destructor has the shape of a destructor, and no
initializer repeats the signature of another (`repeatedInit`, #419). The
destructor comes before the field types, since the compiler reports a
destructor's shape when it resolves the struct, before it resolves a
field's type (#364). So does a repeated initializer (#419). It has
declarable types. Two methods of one name are not checked here:
`checkStruct` checks them with the struct's members. -/
def checkFieldDecls (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  checkFieldNames sd
  checkDeinitDecls sd.name sd.deinitDecls
  if repeatedInit prog sd then throw (.duplicate "__init__")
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

/-- Checks the signature and shape of the initializers `fds` of the struct
`s`, in their order: the compiler resolves them where it resolves the
struct's declaration, before the struct's other methods and every body.
The destructor declarations, which the parser keeps beside them for their
shapes, are not initializers and are checked by `checkDeinitDecls`. -/
def checkInitList (prog : Program) (s : Name) (fds : List FunDecl) : Except CheckError Unit :=
  for fd in fds.filter fun fd => fd.name != "__deinit__" && fd.name != "__del__" do
    checkInitShape s fd
    checkSignature prog fd

/-- Checks the initializers of the struct `sd`, the replaced ones and the
last, in the order they are declared. -/
def checkInitDecls (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  checkInitList prog sd.name sd.replacedInits
  checkInitList prog sd.name sd.init.toList

end MojoGrimoire.Check
