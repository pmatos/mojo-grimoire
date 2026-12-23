import MojoGrimoireProofs.Soundness.ScalarCheckExpr
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker

/-!
The actual declaration checker checks freshness before adding a binding.
For an accepted scalar initializer, it checks the value at the declared
type and preserves the earlier frame until the new local is introduced.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace ScalarStmtCheck

/-- A successful stateful checker sequence has a successful first action
and continues at its resulting state. -/
theorem bind_ok {α β : Type} {x : CheckM α} {f : α → CheckM β} {s s' val}
    (ok : (x >>= f).run s = .ok (val, s')) :
    ∃ a mid, x.run s = .ok (a, mid) ∧ (f a).run mid = .ok (val, s') := by
  change (x s).bind _ = _ at ok
  cases h : x s with
  | error err => simp [h, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    exact ⟨a, mid, h, by simpa [h, Except.bind, StateT.run] using ok⟩

theorem scalar_visible (prog : Program) {t : Ty} (scalar : t = .int ∨ t = .bool) :
    rejectTypeName prog t = pure () := by
  rcases scalar with rfl | rfl <;> rfl

theorem scalar_declarable {t : Ty} (prog : Program) (scalar : t = .int ∨ t = .bool) :
    declarableTy prog t = true := by rcases scalar with rfl | rfl <;> rfl

end ScalarStmtCheck
open ScalarStmtCheck

end MojoGrimoire.Soundness
