import MojoGrimoireProofs.Check.ElaborationStorage
import MojoGrimoireProofs.Check.ElaborationFunctionExit
import MojoGrimoireProofs.Check.ElaborationReceiverAccepted

/-!
The tests of a return, read binding by binding. A `mut` parameter and the
`self` of an initializer must be wholly initialized with no part built from
its fields, and every binding but a borrowed parameter must be allowed to
end, the `self` of a destructor field by field. The return passes exactly
when every binding passes its own tests, so the tests of the receiver can
be carried separately from those of the other bindings.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab FunctionExitPreservation

/-- The tests of a binding read only the binding and the program's
struct declarations, which elaboration keeps. -/
theorem exitBinding_elab (p : Program) (v : VarState) : ExitBinding (elabProgram p) v ↔ ExitBinding p v := by
  simp only [ExitBinding, StoragePreservation.checkEnd_eq]

/-- Whether the tests of a return run in the state `s`. -/
def ExitActive (s : State) : Bool :=
  s.live && (s.phase == .flow || s.allChecks) && (Stage.uses == .uses || s.stage == .ends)

theorem end_of_run (p : Program) (v : VarState) (s : State) (active : ExitActive s = true) (stage : s.stage = .ends)
    (r : Unit) (t : State) (ok : (checkEnd p v).run s = .ok (r, t)) : checkEnd p v = pure () := by
  unfold checkEnd at ok ⊢
  dsimp only at ok ⊢
  generalize (if (v.access == .dying) = true then 1 else 0) = start at ok ⊢
  by_cases bad : cannotEnd p v.ty v.uninit v.moved v.held v.touched v.pieces start = true
  · exfalso
    simp only [bad, ite_true, flowThrowAt, flowCheckAt] at ok
    simp only [ExitActive, Bool.and_eq_true] at active
    have cond : ((s.phase == Phase.flow) = true ∨ s.allChecks = true) ∧
        ((Stage.ends == Stage.uses) = true ∨ (Stage.ends == Stage.ends) = true) :=
      ⟨by simpa using active.1.2, .inr rfl⟩
    simp [StateT.run_bind, StateT.run_get, active.1.1, stage, cond] at ok
    cases ok
  · simp [bad]

/-- A return that passes in an active state at the end of the flow
stages passes the tests of every binding. -/
theorem bindings_of_exit (p : Program) (s : State) (active : ExitActive s = true) (stage : s.stage = .ends)
    (r : Unit) (t : State) (ok : (checkExit p).run s = .ok (r, t)) : ∀ v ∈ s.vars, ExitBinding p v := by
  unfold checkExit flowCheck flowCheckAt at ok
  have act : (s.live && (s.phase == .flow || s.allChecks) && (Stage.uses == .uses || s.stage == .ends)) = true := active
  simp only [StateT.run_bind, StateT.run_get, pure_bind, act, ite_true] at ok
  obtain ⟨⟨u1, s1⟩, first, rest⟩ := bind_ok _ _ ok
  obtain ⟨⟨u2, s2⟩, second, _⟩ := bind_ok _ _ rest
  obtain ⟨same, params⟩ := forIn_each _ s _ (by
    intro v _ r' t' h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
      cases h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
        cases h
      · cases h; exact ⟨rfl, rfl⟩) u1 s1 first
  subst same
  obtain ⟨_, ends⟩ := forIn_each _ s1 _ (by
    intro v _ r' t' h
    split at h
    · simp only [ite_true] at h; cases h; exact ⟨rfl, rfl⟩
    · simp only [ite_true] at h; cases h; exact ⟨rfl, rfl⟩
    · simp only [Bool.false_eq_true, ite_false, StateT.run_bind] at h
      obtain ⟨⟨_, mid⟩, run, fin⟩ := bind_ok _ _ h
      have := end_of_run p v s1 active stage _ _ run
      rw [this] at run
      cases run
      cases fin
      exact ⟨rfl, rfl⟩) u2 s2 second
  intro v mem
  constructor
  · intro param
    have inPrms : v ∈ s1.vars.reverse.filter (·.access == .mutable) ++ s1.vars.filter (·.access == .constructing) := by
      simp only [Bool.or_eq_true] at param
      rcases param with m | c
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_reverse.mpr mem, m⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨mem, c⟩)
    have h := params v inPrms
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
      cases h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
        cases h
      · rename_i c2
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c2
        exact ⟨List.isEmpty_iff.mp c2.1, List.isEmpty_iff.mp c2.2⟩
  · intro nb
    have h := ends v mem
    have other : ∀ (run : (checkEnd p v >>= fun _ => pure (ForInStep.yield PUnit.unit) : CheckM _).run s1 =
        .ok (.yield .unit, s1)), checkEnd p v = pure () := by
      intro run
      simp only [StateT.run_bind] at run
      obtain ⟨⟨_, mid⟩, run, _⟩ := bind_ok _ _ run
      exact end_of_run p v s1 active stage _ _ run
    split at h
    · rename_i hr; simp [hr] at nb
    · rename_i hr; simp [hr] at nb
    · simp only [Bool.false_eq_true, ite_false] at h; exact other h


end MojoGrimoire.Check.ReceiverPreservation
