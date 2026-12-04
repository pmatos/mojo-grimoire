import MojoGrimoire.Soundness.ScalarSimple
import MojoGrimoire.Soundness.ScalarControlEffect
import MojoGrimoire.Soundness.ScalarLoopCheck
import MojoGrimoire.Soundness.ScalarStateEq

/-!
The executable loop checker either keeps its initial head or checks the
condition and the body again from a joined head. Both paths give a
preserved scalar scope from which the interpreter can run every iteration.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck ScalarCheck

/-- The properties of a nested body after it removes its own locals. -/
structure CheckedScalarScope (prog : Program) (body : List Stmt) (before after : Check.State) : Prop where
  run : RunsScope prog before.vars after.vars body
  writes : ScalarChanges (fun x => scalarWritesBlock x body) before.vars after.vars
  vars : ScalarVars after.vars
  live : after.live = before.live
  phase : after.phase = before.phase

/-- Both possible checker paths for a scalar loop imply execution at every budget
at which every function is safe to call with less fuel, given the certificate for each successful check of its body. -/
theorem checkedWhileStmt {prog sig s s' c body} (phase : s.phase = .flow) (live : s.live = true)
    (locals : ScalarVars s.vars) (scalar : scalarExpr c = true)
    (bodyStep : ∀ before after : Check.State, before.phase = .flow → before.live = true → ScalarVars before.vars →
      (checkScope prog sig body).run before = .ok ((),after) → CheckedScalarScope prog body before after)
    (ok : (checkStmt prog sig (.whileLoop c body)).run s = .ok ((),s')) :
    CheckedScalarStmt prog (.whileLoop c body) s s' := by
  have get (t : Check.State) : (MonadState.get : CheckM State).run t = .ok (t,t) := rfl
  have setTo (a b : Check.State) : (set a : CheckM Unit).run b = .ok ((),a) := rfl
  rw [checkStmt, bindOk _ (get s)] at ok
  obtain ⟨⟨⟩,s0,condition,rest⟩ := bind_ok ok
  obtain ⟨s0Eq, typed⟩ := checkedScalarCond phase live locals.noTemps locals.owned scalar () s0 condition
  subst s0
  rw [bindOk _ (get s)] at rest
  obtain ⟨⟨⟩,s1,checkBody,rest⟩ := bind_ok rest
  have first := bodyStep _ _ phase live locals checkBody
  have live1 := first.live.trans live
  rw [bindOk _ (get s1)] at rest
  obtain ⟨⟨⟩,afterGuard,guard,rest⟩ := bind_ok rest
  obtain ⟨guardEq, _⟩ := checkedLoopFull (first.phase.trans phase) live1 live1 guard
  subst afterGuard
  let head : State := { s with
    vars := s.vars.zipWith joinMay s1.vars
    stale := union s.stale s1.stale
    interior := union s.interior s1.interior }
  change ((if s1.live && head != s then _ else _) : CheckM Unit).run s1 = _ at rest
  simp only [live1, Bool.true_and] at rest
  by_cases same : (head == s) = true
  · simp only [bne, same, Bool.not_true, Bool.false_eq_true, ite_false] at rest
    rw [bindOk _ (setTo s s1)] at rest
    change Except.ok (ε := CheckError) ((), {s with events := s1.events}) = _ at rest
    cases rest
    have vars := eqScalarVarsOfBeq locals same
    obtain ⟨run, writes⟩ := scalarLoopOnce typed first.run first.writes vars
    exact .ofScope locals run writes rfl rfl
  · simp only [Bool.not_eq_true] at same
    simp only [bne, same, Bool.not_false, ite_true] at rest
    rw [bindOk _ (setTo head s1)] at rest
    obtain ⟨⟨⟩,c1,secondCond,rest⟩ := bind_ok rest
    have headVars : ScalarVars head.vars := locals.ofLayout first.writes.head.layout
    obtain ⟨c1Eq, headTyped⟩ := checkedScalarCond (s := head) phase live headVars.noTemps headVars.owned scalar () c1 secondCond
    subst c1
    rw [bindOk _ (get head)] at rest
    obtain ⟨⟨⟩,s2,checked,rest⟩ := bind_ok rest
    have second := bodyStep head s2 phase live headVars checked
    rw [bindOk _ (get s2)] at rest
    have live2 := second.live.trans live
    simp only [live2, ite_true] at rest
    rw [bindOk _ (setTo {head with vars := head.vars.zipWith joinMay s2.vars} s2)] at rest
    change Except.ok (ε := CheckError) ((), {head with vars := head.vars.zipWith joinMay s2.vars, events := s1.events}) = _ at rest
    cases rest
    obtain ⟨run, writes⟩ := scalarLoopTwice first.writes headTyped second.run second.writes
    exact .ofScope locals run writes rfl rfl

end MojoGrimoire.Soundness
