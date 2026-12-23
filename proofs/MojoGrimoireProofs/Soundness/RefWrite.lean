import MojoGrimoireProofs.Soundness.RefPlaces
import MojoGrimoireProofs.Soundness.ScalarArgs
import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Check.RefWrites
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.ScalarCheckState
import MojoGrimoireProofs.Soundness.ScalarPrintCheck
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarControlEffect

/-!
A write through a reference to an `Int` or a `Bool`, `r = e`, in the
scalar frame. The reference is bound into a whole variable `y` (`RefRoot`).
Where `y` is initialized, the write evaluates `e`, which may change the
scalars of the variables in scope, and overwrites `y`'s cell with a scalar
of the reference's type (`execRefAssign`). The variables in scope, their
bindings and their checker states stay as they were, and the store
changes only in cells of the variables in scope (`RunsStmt.refAssign`).
The check of `r = e` records a change only, and finds `y` initialized
where ownership is validated (`refAssign_scalar`), so the statement keeps
the frame's shape and writes no variable that the checker tracks: `y`
stays initialized, as it was (`checkedRefAssignStmt`).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open ScalarCheck

/-- Overwriting a cell that a variable of `env` names, holding a scalar,
with a scalar of the same type overwrites the store for `env`. -/
theorem Overwrites.setCell {env : Env} {store : Array Value} {loc : Nat} {t : Ty} {w w' : Value}
    (named : ∃ b ∈ env, b.2.ref.loc = loc) (slot : store[loc]? = some w) (typed : ScalarValue t w)
    (typed' : ScalarValue t w') : Overwrites env store (store.set! loc w') := by
  have lt : loc < store.size := (getElem?_eq_some_iff.mp slot).choose
  refine ⟨by simp, fun i _ => ?_⟩
  by_cases same : i = loc
  · subst same
    exact .inr ⟨named, .inl ⟨t, w, w', slot, by simp [lt], typed, typed'⟩⟩
  · exact .inl (by simp [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm same)])

end MojoGrimoire.Soundness
