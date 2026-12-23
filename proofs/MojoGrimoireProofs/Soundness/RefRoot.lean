import MojoGrimoireProofs.Soundness.ScalarFrame

/-!
Where a reference to an `Int` or a `Bool` into a whole variable points in
the scalar frame. A reference that lies at a variable is bound at that
variable's own reference (`At.var_ref`). A reference into a whole variable
`y` is bound where `y`'s binding points (`RefFrame`); `y` is in scope, no
reference, of the reference's type (`ScalarFrameAt.refRoot`), and a variable
that may change when the reference may be changed through
(`PositionalRooted.rootMutable`). So `y` has a cell of that type, which
holds a scalar where `y` is initialized (`ScalarFrame.refCell`), and the
reference is bound at its root. Reads (`RefRead`), writes (`RefWrite`) and
the arguments of a call passed `mut` (`ScalarArgs`) use these facts.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A reference that lies at a variable is that variable's own reference. -/
theorem At.var_ref {env : Env} {y : Name} {r : Ref} {c : Binding} (origin : At env (.var y) r)
    (held : env.lookup y = some c) : r = c.ref := by
  cases origin with
  | var found => rw [held] at found; cases found; rfl

end MojoGrimoire.Soundness
