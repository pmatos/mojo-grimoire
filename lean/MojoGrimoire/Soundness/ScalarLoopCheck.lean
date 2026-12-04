import MojoGrimoire.Soundness.ScalarJoin

/-!
A successful flow-phase loop check rules out a newly uninitialized part.
On scalar roots this means every definitely initialized incoming
variable is still definitely initialized after the body.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarLoopCheck

/-- The body of the loop check on the supplied pairs of variable states. -/
def visit (pairs : List (VarState × VarState)) : CheckM Unit := do
  for (v,w) in pairs do
    let fresh := w.uninit.filter (fun u => !v.uninit.any (·.isPrefixOf u)) ++
      w.moved.filter fun m => !v.moved.contains m && !v.uninit.any (·.isPrefixOf m)
    if let some u := fresh.head? then throw (CheckError.uninitializedUse (partPlace v.name u))

/-- If the loop check finds no fresh part, a previously initialized root
cannot have a nonempty list of uninitialized parts after the body. -/
theorem fullOfNoFresh (v w : VarState)
    (none : (w.uninit.filter (fun u => !v.uninit.any (·.isPrefixOf u)) ++
      w.moved.filter (fun m => !v.moved.contains m && !v.uninit.any (·.isPrefixOf m))).head? = none)
    (before : initialized v.uninit [] = true) : initialized w.uninit [] = true := by
  rw [initialized_root] at before ⊢
  have empty : v.uninit = [] := List.isEmpty_iff.mp before
  cases after : w.uninit with
  | nil => rfl
  | cons u rest => simp [after, empty] at none

/-- Visiting the paired variables is read-only. Each surviving pair
preserves the root's definite initialization. -/
theorem visit_ok (pairs : List (VarState × VarState)) {s s' : Check.State}
    (ok : (visit pairs).run s = .ok ((), s')) : s' = s ∧
    ∀ vw ∈ pairs, initialized vw.1.uninit [] = true → initialized vw.2.uninit [] = true := by
  induction pairs with
  | nil =>
    change Except.ok (ε := CheckError) ((), s) = .ok ((), s') at ok
    cases ok
    simp
  | cons pair rest ih =>
    obtain ⟨v,w⟩ := pair
    cases fresh : (w.uninit.filter (fun u => !v.uninit.any (·.isPrefixOf u)) ++
      w.moved.filter (fun m => !v.moved.contains m && !v.uninit.any (·.isPrefixOf m))).head? with
    | some u =>
      simp only [visit, List.forIn_cons, fresh] at ok
      contradiction
    | none =>
      have tail : (visit rest).run s = .ok ((), s') := by
        simpa only [visit, List.forIn_cons, fresh, pure_bind] using ok
      obtain ⟨state, remain⟩ := ih tail
      refine ⟨state, ?_⟩
      intro vw mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fullOfNoFresh v w fresh
      · exact remain vw mem

end ScalarLoopCheck

/-- Success of the executable flow check for a live loop body leaves the
checker state unchanged, and every root initialized before the body is
still initialized after it. -/
theorem checkedLoopFull {before after s s' : Check.State} (phase : s.phase = .flow)
    (reachable : s.live = true) (live : after.live = true) (check : (checkLoop before after).run s = .ok ((), s')) :
    s' = s ∧ ∀ vw ∈ before.vars.zip after.vars,
      initialized vw.1.uninit [] = true → initialized vw.2.uninit [] = true := by
  apply ScalarLoopCheck.visit_ok
  have atState : (getThe State : CheckM State) s = .ok (s, s) := rfl
  unfold checkLoop flowCheck flowCheckAt at check
  simp only [bind, StateT.bind, StateT.run, get, atState, Except.bind, reachable, phase, ite_true, live] at check
  exact check

end MojoGrimoire.Soundness
