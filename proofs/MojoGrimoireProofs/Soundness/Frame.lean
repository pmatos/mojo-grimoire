import MojoGrimoire.Soundness.Statement
import MojoGrimoireProofs.Soundness.ValuePath

/-!
The slot that a binding and a field path locate in the store, without
demanding that it has been initialized.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The contents reached by following a binding and then a field path,
without demanding that the slot has been initialized. -/
def slotAt (m : Machine) (b : Binding) (path : Path) : Option Value := do
  let root ← m.store[b.ref.loc]?
  root.part (b.ref.path ++ path.map Step.field)

end MojoGrimoire.Soundness
