import MojoGrimoire.Check.Declarations

/-!
The rules that the traits a struct declares set on its declaration, past
those of copying. A struct that declares `TrivialRegisterPassable` holds
only fields whose types are register-passable too, and declares no
destructor; a struct that breaks either rule breaks the trait,
`traitConformance`, the one class that the human chose on 2026-11-21 for
a struct that breaks a trait it declares (#217).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The trait whose rules on a declaration `traitConformance` reports here. -/
def trivialTrait : Name := "TrivialRegisterPassable"

/-- Rejects a struct that declares `TrivialRegisterPassable` and a
destructor, `__deinit__` or its older name `__del__`: its values are
destroyed trivially. The compiler reports it where it resolves the
struct, once its fields have distinct names and no method has a field's
name (`checkFieldNames`), and before the destructor's shape, the types
of the fields and the initializers. A struct that `declaresDestructor`
has one, and so does one whose destructor declarations are kept beside
its initializers. -/
def checkTrivialDestructor (sd : StructDecl) : Except CheckError Unit := do
  unless sd.registerPassable && (declaresDestructor sd || !sd.deinitDecls.isEmpty) do return
  checkFieldNames sd
  throw (.traitConformance sd.name trivialTrait)

/-- Whether the struct `sd` declares `TrivialRegisterPassable` and has a
field whose type is not register-passable. A register-passable type is
one used by value (`byValueIn`): an `Int`, a `Bool`, `None`, a thin function
or a struct that declares `TrivialRegisterPassable`, whatever its own fields; a list,
an array or another struct is not. -/
def trivialMisfit (prog : Program) (sd : StructDecl) : Bool :=
  sd.registerPassable && sd.fields.any fun (_, t) => !byValueIn prog t

/-- A parameter whose origin cannot be returned once every name resolves
(#225, #888). A `read` parameter passed by value fails earlier, at its
name. A struct that declares `RegisterPassable` has the same restriction
on origins without the copy rules of `TrivialRegisterPassable`. -/
def registerOrigin (prog : Program) (p : Param) : Bool :=
  let explicit := match p.ty with
    | .struct s => (findStruct prog s).any (·.conformances.contains "RegisterPassable")
    | _ => false
  match p.conv with
  | .read => explicit
  | .mutable | .owned => byValueIn prog p.ty || explicit
  | _ => false

end MojoGrimoire.Check
