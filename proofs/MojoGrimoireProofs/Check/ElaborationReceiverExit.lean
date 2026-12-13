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

/-- The tests of a return for one binding: a `mut` parameter or the `self`
of an initializer is wholly initialized with no part built from its
fields, and any binding but a borrowed parameter may end. -/
def ExitBinding (p : Program) (v : VarState) : Prop :=
  ((v.access == .mutable || v.access == .constructing) = true → v.uninit = [] ∧ v.pieces = []) ∧
  ((v.access matches .readOnly | .refParam) = false → checkEnd p v = pure ())

/-- A return passes when every binding passes its tests. -/
theorem exit_of_bindings (p : Program) (s : State) (each : ∀ v ∈ s.vars, ExitBinding p v) :
    (checkExit p).run s = .ok ((), s) := by
  unfold checkExit flowCheck flowCheckAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  next _ =>
    let prms := (s.vars.reverse.filter (·.access == .mutable)) ++ s.vars.filter (·.access == .constructing)
    have hp (v : VarState) (mem : v ∈ prms) : v.uninit = [] ∧ v.pieces = [] := by
      simp only [prms, List.mem_append, List.mem_filter, List.mem_reverse] at mem
      rcases mem with ⟨inVars, m⟩ | ⟨inVars, c⟩
      · exact (each v inVars).1 (by simp [m])
      · exact (each v inVars).1 (by simp [c])
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    change ((forIn prms PUnit.unit _ >>= fun _ => forIn s.vars PUnit.unit _ >>= fun _ => pure () : CheckM Unit).run s) = _
    rw [pure_forIn prms _ (by intro v h; obtain ⟨a, b⟩ := hp v h; simp [a, b])]
    simp only [pure_bind]
    rw [pure_forIn s.vars _ (by
      intro v h
      split
      · rfl
      · rfl
      · rename_i notRead notRef
        have nb : (v.access matches .readOnly | .refParam) = false := by
          cases hv : v.access <;> simp_all
        simp only [Bool.false_eq_true, ite_false]
        rw [(each v h).2 nb]; rfl)]
    rfl
  next _ => rfl

/-- The tests of a binding read only the binding and the program's
struct declarations, which elaboration keeps. -/
theorem exitBinding_elab (p : Program) (v : VarState) : ExitBinding (elabProgram p) v ↔ ExitBinding p v := by
  simp only [ExitBinding, StoragePreservation.checkEnd_eq]

/-- Whether the tests of a return run in the state `s`. -/
def ExitActive (s : State) : Bool :=
  s.live && (s.phase == .flow || s.allChecks) && (Stage.uses == .uses || s.stage == .ends)

theorem forIn_each {α : Type} (xs : List α) (s : State) (f : α → PUnit → CheckM (ForInStep PUnit))
    (still : ∀ x ∈ xs, ∀ r t, (f x .unit).run s = .ok (r, t) → r = .yield .unit ∧ t = s)
    (u : PUnit) (t : State) (ok : (forIn xs PUnit.unit f).run s = .ok (u, t)) :
    t = s ∧ ∀ x ∈ xs, (f x .unit).run s = .ok (.yield .unit, s) := by
  induction xs with
  | nil => cases ok; exact ⟨rfl, fun x h => by cases h⟩
  | cons y rest ih =>
    rw [List.forIn_cons, StateT.run_bind] at ok
    cases hy : (f y .unit).run s with
    | error e => rw [hy] at ok; cases ok
    | ok pair =>
      obtain ⟨r, t'⟩ := pair
      obtain ⟨rfl, rfl⟩ := still y List.mem_cons_self r t' hy
      rw [hy] at ok
      obtain ⟨same, tail⟩ := ih (fun x mem => still x (List.mem_cons_of_mem _ mem)) ok
      refine ⟨same, fun x mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | later
      · exact hy
      · exact tail x later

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
