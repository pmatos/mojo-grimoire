import MojoGrimoireProofs.Check.ElaborationStorage
import MojoGrimoireProofs.Check.ElaborationDyingEntry
import MojoGrimoireProofs.Check.EnvCases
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

/-- A return passes when every binding passes its tests, in a point that no handler
without errors holds. -/
theorem exit_of_bindings (p : Program) (s : State) (reached : s.phantom = false) (each : ∀ v ∈ s.vars, ExitBinding p v) :
    (checkExit p).run s = .ok ((), s) := by
  unfold checkExit flowCheck flowCheckAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  next _ =>
    let prms := s.keptParams ++ s.vars.filter (·.access == .constructing)
    have hp (v : VarState) (mem : v ∈ prms) : v.uninit = [] ∧ v.pieces = [] := by
      simp only [prms, State.keptParams, reached, Bool.false_and, Bool.or_false, List.mem_append, List.mem_filter, List.mem_reverse] at mem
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


end MojoGrimoire.Check.ReceiverPreservation
