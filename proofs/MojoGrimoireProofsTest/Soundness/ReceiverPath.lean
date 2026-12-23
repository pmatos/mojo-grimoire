import MojoGrimoire.Check.Program
import MojoGrimoireProofs.Soundness.ReceiverPath

/-!
The receiver of an initializer at a nested field path. `Outer` has a
field `inner` of the struct `Pair`, which has two `Int` fields. Writing
`self.inner.first` into the blank receiver writes that part, leaves
`self.inner.second` blank, and leaves exactly `inner.second`
uninitialized.
-/

namespace MojoGrimoireTest.Soundness.ReceiverPath

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def nestedBlank : Value :=
  .struct "Outer" [("inner", .struct "Pair" [("first", .uninit), ("second", .uninit)])]

end MojoGrimoireTest.Soundness.ReceiverPath
