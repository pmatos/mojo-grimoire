import MojoGrimoireProofs.Soundness.ScalarLocals

/-!
A print of scalars and literal text either stops early, for lack of
fuel or stack or at an index out of bounds, or succeeds, in the order `printOrder` states: every argument is evaluated,
from left to right, before any is read. A successful print keeps the
local environment and overwrites the store for its variables: a call
among its arguments may add cells and overwrite the scalars of variables
passed `mut`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- An evaluated argument of `print` that loads still loads in a store
that overwrites its own. -/
theorem PartLoads.overwrite {env : Env} {store store' : Array Value} {part : Sum String Operand}
    (h : PartLoads store part) (more : Overwrites env store store') : PartLoads store' part := by
  match part, h with
  | .inl _, _ => trivial
  | .inr _, ⟨t, typed⟩ => exact ⟨t, typed.overwrite more⟩

end MojoGrimoire.Soundness
