import MojoGrimoire.Soundness.ScalarSimple
import MojoGrimoire.Soundness.ScalarControlEffect
import MojoGrimoire.Soundness.ScalarLoopCheck
import MojoGrimoire.Soundness.ScalarStateEq

/-!
The executable loop checker either keeps its initial head or checks the
condition and the body again from a joined head. Both paths give a
preserved scalar scope from which the interpreter can run every iteration.
A body that always returns runs at most once, and the checker keeps the
incoming state.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck ScalarCheck

/-- The properties of a nested body after it removes its own locals. -/
structure CheckedScalarScope (prog : Program) (res : Ty) (body : List Stmt) (before after : Check.State) :
    Prop where
  run : Strict before → RunsScope prog res before.vars after.vars after.live body
  writes : after.live = true → ScalarChanges (fun x => scalarWritesBlock x body) before.vars after.vars
  vars : ScalarVars after.vars
  live : after.live = (before.live && fallsBlock body)
  phase : after.phase = before.phase
  quiet : after.allChecks = before.allChecks

/-- The checker state after a body is in the same mode as before it. -/
theorem CheckedScalarScope.mode' {prog res body before after}
    (checked : CheckedScalarScope prog res body before after) (mode : ScalarMode before) :
    ScalarMode after :=
  ⟨checked.phase ▸ mode.phase, checked.quiet ▸ mode.quiet⟩

/-- A checked body runs, finishing as its exit state's reachability says. -/
theorem CheckedScalarScope.runs {prog res body before after} {live : Bool}
    (checked : CheckedScalarScope prog res body before after) (strict : Strict before)
    (eq : after.live = live) : RunsScope prog res before.vars after.vars live body :=
  eq ▸ checked.run strict

/-- The loop check that compares the head with the body's exit only reads
the state. -/
theorem checkLoop_same {before after s s' : Check.State} (mode : ScalarMode s)
    (check : (checkLoop before after).run s = .ok ((), s')) : s' = s := by
  by_cases strict : Strict s
  · cases live : after.live with
    | true => exact (checkedLoopFull strict.2 strict.1 live check).1
    | false =>
      have reads : CheckReads (checkLoop before after) s (fun _ => True) := by
        unfold checkLoop flowCheck flowCheckAt
        apply CheckReads.bind (CheckReads.get s)
        rintro _ rfl
        split
        · simp only [live, Bool.false_eq_true, ite_false]
          exact CheckReads.pure _ trivial
        · exact CheckReads.pure _ trivial
      exact (reads () s' check).1
  · unfold checkLoop flowCheck at check
    rw [ScalarCheck.flowCheckAt_loose mode strict] at check
    cases check
    rfl

/-- Both possible checker paths for a scalar loop imply execution at every
budget at which every function is safe to call with less fuel, given the
certificate for each successful check of its body. A body that always
returns leaves the incoming state. -/
theorem checkedWhileStmt {prog sig res s s' c body} (mode : ScalarMode s)
    (locals : ScalarVars s.vars) (scalar : scalarExpr c = true)
    (bodyStep : ∀ before after : Check.State, ScalarMode before → ScalarVars before.vars →
      (checkScope prog sig body).run before = .ok ((),after) → CheckedScalarScope prog res body before after)
    (ok : (checkStmt prog sig (.whileLoop c body)).run s = .ok ((),s')) :
    CheckedScalarStmt prog res (.whileLoop c body) s s' := by
  have get (t : Check.State) : (MonadState.get : CheckM State).run t = .ok (t,t) := rfl
  have setTo (a b : Check.State) : (set a : CheckM Unit).run b = .ok ((),a) := rfl
  rw [checkStmt, bindOk _ (get s)] at ok
  obtain ⟨⟨⟩,s0,condition,rest⟩ := bind_ok ok
  obtain ⟨s0Eq, typed⟩ := checkedScalarCond mode locals.noTemps locals.owned scalar () s0 condition
  subst s0
  rw [bindOk _ (get s)] at rest
  obtain ⟨⟨⟩,s1,checkBody,rest⟩ := bind_ok rest
  have first := bodyStep _ _ mode locals checkBody
  rw [bindOk _ (get s1)] at rest
  obtain ⟨⟨⟩,afterGuard,guard,rest⟩ := bind_ok rest
  have guardEq := checkLoop_same (first.mode' mode) guard
  subst afterGuard
  let head : State := { s with
    vars := s.vars.zipWith joinMay s1.vars
    stale := union s.stale s1.stale
    interior := union s.interior s1.interior }
  change ((if s1.live && head != s then _ else _) : CheckM Unit).run s1 = _ at rest
  cases live1 : s1.live with
  | false =>
    simp only [live1, Bool.false_and, Bool.false_eq_true, ite_false] at rest
    rw [bindOk _ (setTo s s1)] at rest
    change Except.ok (ε := CheckError) ((), {s with events := s1.events}) = _ at rest
    cases rest
    have dead : s.live = true → fallsBlock body = false := by
      intro h; have := first.live; rw [live1, h, Bool.true_and] at this; exact this.symm
    refine ⟨fun strict => ?_, fun h => ?_, locals, by simp [falls], rfl, rfl⟩
    · change RunsStmt prog res s.vars s.vars s.live _
      rw [strict.1]
      have bodyRuns := (first.runs strict live1).dead s.vars false
      exact RunsStmt.loop (.refl _) (typed.strict strict) bodyRuns (.refl _) rfl
    · exact ⟨[], _, rfl, (ScalarChanges.unchanged _).congr fun x => by simp [scalarWrites, dead h]⟩
  | true =>
    have liveS : s.live = true := by
      have := first.live; rw [live1] at this; exact (Bool.and_eq_true_iff.mp this.symm).1
    have falls1 : fallsBlock body = true := by
      have := first.live; rw [live1] at this; exact (Bool.and_eq_true_iff.mp this.symm).2
    have bodyWrites : ∀ x, scalarWritesBlock x body = scalarWrites x (.whileLoop c body) := by
      intro x; simp [scalarWrites, falls1]
    simp only [live1, Bool.true_and] at rest
    have writes1 := (first.writes live1).congr bodyWrites
    by_cases same : (head == s) = true
    · simp only [bne, same, Bool.not_true, Bool.false_eq_true, ite_false] at rest
      rw [bindOk _ (setTo s s1)] at rest
      change Except.ok (ε := CheckError) ((), {s with events := s1.events}) = _ at rest
      cases rest
      have vars := eqScalarVarsOfBeq locals same
      refine .ofScope locals rfl (fun strict => ?_) ?_ rfl rfl rfl
      · exact (scalarLoopOnce (typed.strict strict) (first.runs strict live1) writes1 vars).1
      · have joined : s.vars.zipWith joinMay s1.vars = s.vars := vars
        have h := writes1.head
        rw [joined] at h
        exact h
    · simp only [Bool.not_eq_true] at same
      simp only [bne, same, Bool.not_false, ite_true] at rest
      rw [bindOk _ (setTo head s1)] at rest
      obtain ⟨⟨⟩,c1,secondCond,rest⟩ := bind_ok rest
      have headVars : ScalarVars head.vars := locals.ofLayout (first.writes live1).head.layout
      have headMode : ScalarMode head := ⟨mode.phase, mode.quiet⟩
      obtain ⟨c1Eq, headTyped⟩ :=
        checkedScalarCond (s := head) headMode headVars.noTemps headVars.owned scalar () c1 secondCond
      subst c1
      rw [bindOk _ (get head)] at rest
      obtain ⟨⟨⟩,s2,checked,rest⟩ := bind_ok rest
      have second := bodyStep head s2 headMode headVars checked
      rw [bindOk _ (get s2)] at rest
      have live2 : s2.live = true := by rw [second.live]; exact Bool.and_eq_true_iff.mpr ⟨liveS, falls1⟩
      simp only [live2, ite_true] at rest
      rw [bindOk _ (setTo {head with vars := head.vars.zipWith joinMay s2.vars} s2)] at rest
      change Except.ok (ε := CheckError)
        ((), {head with vars := head.vars.zipWith joinMay s2.vars, events := s1.events}) = _ at rest
      cases rest
      have writes2 := (second.writes live2).congr bodyWrites
      refine .ofScope locals rfl (fun strict => (scalarLoopTwice writes1 (headTyped.strict strict)
        (second.runs strict live2) writes2).1) (writes1.head.repeat writes2.head) rfl rfl rfl

end MojoGrimoire.Soundness
