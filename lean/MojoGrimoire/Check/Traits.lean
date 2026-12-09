import MojoGrimoire.Check.Shape

/-!
The rules that the traits a struct declares set on its declaration. A
struct whose values a trait makes copyable has the method `copy`, and
each of its fields can be copied as the trait requires. A struct that
declares `TrivialRegisterPassable` holds only fields whose types are
register-passable too, and declares no destructor; a struct that breaks
either rule breaks the trait, `traitConformance`, the one class that the
human chose on 2026-11-21 for a struct that breaks a trait it declares
(#217).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Rejects a struct whose values a trait gives the method `copy` and that
has a field named `copy`: the compiler reports "invalid redefinition of
'copy'" where it resolves the struct, whether or not a value copies
anything. `Copyable`, `ImplicitlyCopyable` and `TrivialRegisterPassable`
give it, and `Movable` alone does not: a field named `copy` of such a
struct is the field that `p.copy()` calls, and has no `__call__` (#429). -/
def checkCopyField (sd : StructDecl) : Except CheckError Unit :=
  if sd.copying != .none && (fieldTy sd "copy").isSome then throw (.duplicate "copy")
  else pure ()

/-- Checks that every field of the struct `sd` can be copied as `sd`
declares its values are: at all for `Copyable`, implicitly for
`ImplicitlyCopyable`. The first field that cannot is the error, since the
compiler cannot synthesize the copy initializer from it (#164). With
`cycles`, a field on a cycle of fields that the fixed compiler rejects is
the error at its place too, as the pin reports it in the implicit copy
initializer that follows `__init__`. -/
def checkCopying (prog : Program) (sd : StructDecl) (cycles : Bool := false) :
    Except CheckError Unit :=
  for (f, t) in sd.fields do
    if cycles && rejectedCycle prog sd.name t then throw (.recursiveStruct sd.name)
    let ok := match sd.copying with
      | .none => true
      | .explicit => copyingOf prog t != Copying.none
      | .implicit => copyingOf prog t == Copying.implicit
    unless ok do throw (CheckError.uncopyableField sd.name f t)

/-- The trait whose rules on a declaration `traitConformance` reports here. -/
def trivialTrait : Name := "TrivialRegisterPassable"

/-- Rejects a struct that declares `TrivialRegisterPassable` and a
destructor, `__deinit__` or its older name `__del__`: its values are
destroyed trivially. The compiler reports it where it resolves the
struct, once its fields have distinct names and no method has a field's
name, and before the destructor's shape, the types of the fields and the
initializers. A struct that `declaresDestructor` has one, and so does one
whose destructor declarations are kept beside its initializers. -/
def checkTrivialDestructor (sd : StructDecl) : Except CheckError Unit := do
  unless sd.registerPassable && (declaresDestructor sd || !sd.deinitDecls.isEmpty) do return
  checkDistinct (sd.fields.map (·.1))
  if let some m := (sd.methods.map (·.name)).find? fun m => (fieldTy sd m).isSome then
    throw (.duplicate m)
  throw (.traitConformance sd.name trivialTrait)

/-- Whether the struct `sd` declares `TrivialRegisterPassable` and has a
field whose type is not register-passable. A register-passable type is
one used by value (`byValueIn`): an `Int`, a `Bool`, `None`, or a struct
that declares `TrivialRegisterPassable`, whatever its own fields; a list,
an array or another struct is not. -/
def trivialMisfit (prog : Program) (sd : StructDecl) : Bool :=
  sd.registerPassable && sd.fields.any fun (_, t) => !byValueIn prog t

end MojoGrimoire.Check
