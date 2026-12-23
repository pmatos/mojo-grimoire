import MojoGrimoireProofs.Check.ElaborationDropUnary

/-!
The pieces of the check of a subscript's index (`checkIndex`) that the
step of `TypeCleanup.DropBelow` for it needs. The check runs inside
`inIndex`, which sets and restores one flag of the state, so it is tracked
when its body is. An index of a list or an array that is no place, list
literal or string is checked by `resultCopyLast`, whose handler always
fails again, so it is tracked when the index's check is. A second wrapper
around an index (`WrapsInner.after`) releases its places once the index
is checked: an empty inner wrapper checks as the operation it wraps, a
binary operation included (`inner_empty`), and the releases keep the shape
(`tracks_released`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem copyLast_ok (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool) {s mid : State}
    {t0 : Ty} (h : (check false).run s = .ok (t0,mid)) :
    (resultCopyLast e fit t check retry).run s = (expectArg fit t t0).run mid := by
  unfold resultCopyLast
  rw [bind_value (catch_ok h)]

/-- `resultCopyLast` fails whenever the check as a value fails: its handler
throws again. -/
theorem copyLast_fails (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool) {s : State}
    {e0 : CheckError} (h : (check false).run s = .error e0) :
    ∃ e', (resultCopyLast e fit t check retry).run s = .error e' := by
  cases hr : (resultCopyLast e fit t check retry).run s with
  | error e' => exact ⟨e',rfl⟩
  | ok pair =>
    exfalso
    unfold resultCopyLast at hr
    obtain ⟨v,u,handled,_⟩ := bind_success hr
    rw [try_fails _ _ _ _ h] at handled
    dsimp only at handled
    repeat' (first | (cases handled; done) | (obtain ⟨_,_,_,handled⟩ := bind_success handled) | split at handled)

end MojoGrimoire.Check.TypeCleanup
