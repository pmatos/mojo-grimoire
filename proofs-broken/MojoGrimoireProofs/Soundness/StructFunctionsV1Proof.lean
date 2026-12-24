import MojoGrimoireProofs.Soundness.StructFunctionsV1

/-!
The first widening of `StructFunctions` fits the shared soundness proof.
A forwarded borrow is an argument at a particular position. It need
not be a scalar operand or a new construction. No argument is a list
element, even when the initializer takes a mutable scalar parameter.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Accepted source programs in the fragment run safely after their one
elaboration, for every amount of fuel. -/
theorem soundStructFunctionsV1 : SoundOnSource StructFunctions.v1 :=
  fun p fragment accepted fuel => runOpFunctions p fragment.ops accepted fuel _

/-- Accepted source programs of the struct fragment run safely. -/
theorem soundStructFunctions : SoundOnSource StructFunctions :=
  soundStructFunctionsV1

end MojoGrimoire.Soundness
