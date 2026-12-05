import MojoGrimoire.Soundness.ScalarCheckState

/-!
Leaving a scalar scope may fail a generic destruction check, but success
can only drop the scope's new checker bindings and filter the recorded
reference metadata. The outer locals are retained in order.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck

/-- The check for a local that goes out of scope is read-only. -/
theorem endReads (prog : Program) (s : Check.State) (v : VarState) :
    CheckReads (checkEnd prog v) s (fun _ => True) := by
  unfold checkEnd
  dsimp only
  by_cases bad : cannotEnd prog v.ty v.uninit v.moved v.held v.touched v.pieces
      (if v.access == .dying then 1 else 0) = true
  · simp only [bad, ite_true]
    unfold flowThrowAt flowCheckAt
    apply CheckReads.bind (CheckReads.get s)
    rintro state rfl
    split
    · exact CheckReads.fail _
    · exact CheckReads.pure _ trivial
  · simp only [bad]
    exact CheckReads.pure _ trivial

/-- Visiting the locals due to leave a scope is read-only. -/
theorem endsRead (prog : Program) (s : Check.State) (vars : List VarState) :
    CheckReads (forIn vars PUnit.unit fun v _ => do checkEnd prog v; pure (ForInStep.yield PUnit.unit))
      s (fun _ => True) := by
  induction vars with
  | nil => exact CheckReads.pure _ trivial
  | cons v tail ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    apply CheckReads.bind (endReads prog s v)
    intro _ _
    exact ih

/-- The final checker variables are the suffix of the body variables that
remains when returning to the enclosing scope. The phase, the
reachability flag and the checks that are on survive unchanged. -/
theorem checkedScopeExit {prog : Program} {s s' : Check.State} (n : Nat)
    (ok : (endScope prog n).run s = .ok ((), s')) :
    s'.vars = s.vars.drop (s.vars.length - n) ∧ s'.live = s.live ∧ s'.phase = s.phase ∧
      s'.allChecks = s.allChecks := by
  unfold endScope at ok
  have get : (MonadState.get : CheckM State).run s = .ok (s,s) := rfl
  rw [ScalarCheck.bindOk _ get] at ok
  dsimp only at ok
  cases live : s.live with
  | false =>
    simp only [live, Bool.false_eq_true, ite_false] at ok
    cases ok
    exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [live, ite_true] at ok
    obtain ⟨done, mid, step, last⟩ := bind_ok ok
    obtain ⟨rfl, _⟩ := endsRead prog s _ done mid step
    cases last
    exact ⟨rfl, rfl, rfl, rfl⟩

end MojoGrimoire.Soundness
