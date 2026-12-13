import MojoGrimoireProofs.Soundness.ScalarSimple
import MojoGrimoireProofs.Soundness.ScalarControlEffect
import MojoGrimoireProofs.Soundness.ScalarJoin
import MojoGrimoireProofs.Soundness.ScalarStateEq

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
structure CheckedScalarScope (prog : Program) (L R : List Name) (P : List (Name × Ty)) (res : Ty) (body : List Stmt) (before after : Check.State) :
    Prop where
  run : Strict before → RunsScope prog res before.vars after.vars after.live body
  writes : after.live = true → ScalarChanges (fun x => scalarWritesBlock R x body) before.vars after.vars
  vars : ScalarVars L R P after.vars
  live : after.live = (before.live && fallsBlock body)
  phase : after.phase = before.phase
  quiet : after.allChecks = before.allChecks

/-- A checked body runs, finishing as its exit state's reachability says. -/
theorem CheckedScalarScope.runs {L R : List Name} {P : List (Name × Ty)} {prog res body before after} {live : Bool}
    (checked : CheckedScalarScope prog L R P res body before after) (strict : Strict before)
    (eq : after.live = live) : RunsScope prog res before.vars after.vars live body :=
  eq ▸ checked.run strict

/-- Both possible checker paths for a scalar loop imply execution at every
budget at which every function is safe to call with less fuel, given the
certificate for each successful check of its body. A body that always
returns leaves the incoming state. -/
theorem checkedWhileStmt {L R : List Name} {P : List (Name × Ty)} {prog sig res s s' c body} (mode : ScalarMode s)
    (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (h : opExpr prog P c = true) (avoid : opListUses prog L R c = true)
    (free : blockOwnExits body = false)
    (bodyStep : ∀ before after : Check.State, ScalarMode before → ScalarVars L R P before.vars →
      (checkScope prog sig body).run before = .ok ((),after) → CheckedScalarScope prog L R P res body before after)
    (ok : (checkStmt prog sig (.whileLoop c body)).run s = .ok ((),s')) :
    CheckedScalarStmt prog L R P res (.whileLoop c body) s s' := by
  have get (t : Check.State) : (MonadState.get : CheckM State).run t = .ok (t,t) := rfl
  have setTo (a b : Check.State) : (set a : CheckM Unit).run b = .ok ((),a) := rfl
  rw [checkStmt, ite_eq_right_of_eq_false _ _ (show (blockOwnExits body = true) = False by simp [free]),
    bindOk _ (get s)] at ok
  obtain ⟨⟨⟩,s0,condition,rest⟩ := bind_ok ok
  obtain ⟨s0Eq, typed⟩ := checkedScalarCond mode fragment locals.noTemps locals.access h avoid
    s.changes () s0 condition
  generalize s0.changes = c0 at s0Eq
  subst s0
  rw [bindOk _ (get _)] at rest
  obtain ⟨⟨⟩,s1,checkBody,rest⟩ := bind_ok rest
  have first := bodyStep _ _ (mode.changes c0) locals checkBody
  rw [bindOk _ (get s1)] at rest
  obtain ⟨⟨⟩,afterGuard,-,rest⟩ := bind_ok rest
  let head : State := { s with
    vars := s.vars.zipWith joinMay s1.vars
    stale := union s.stale s1.stale
    interior := union s.interior s1.interior }
  change ((if s1.live && head != s then _ else _) : CheckM Unit).run afterGuard = _ at rest
  cases live1 : s1.live with
  | false =>
    simp only [live1, Bool.false_and, Bool.false_eq_true, ite_false] at rest
    rw [bindOk _ (setTo _ afterGuard)] at rest
    change Except.ok (ε := CheckError) ((), {s with changes := c0, events := s1.events}) = _ at rest
    cases rest
    have dead : s.live = true → fallsBlock body = false := by
      intro h; have := first.live; rw [live1, h, Bool.true_and] at this; exact this.symm
    refine ⟨fun strict => ?_, fun h => ?_, locals, by simp [falls], rfl, rfl⟩
    · change RunsStmt prog res s.vars s.vars s.live _
      rw [strict.1]
      have bodyRuns := (first.runs strict live1).dead s.vars false
      exact RunsStmt.loop (.refl _) (typed.strict strict) bodyRuns (.refl _)
    · exact ⟨[], _, rfl, (ScalarChanges.unchanged _).congr fun x => by simp [scalarWrites, dead h]⟩
  | true =>
    have liveS : s.live = true := by
      have := first.live; rw [live1] at this; exact (Bool.and_eq_true_iff.mp this.symm).1
    have falls1 : fallsBlock body = true := by
      have := first.live; rw [live1] at this; exact (Bool.and_eq_true_iff.mp this.symm).2
    have bodyWrites : ∀ x, scalarWritesBlock R x body = scalarWrites R x (.whileLoop c body) := by
      intro x; simp [scalarWrites, falls1]
    simp only [live1, Bool.true_and] at rest
    have writes1 := (first.writes live1).congr bodyWrites
    by_cases same : (head == s) = true
    · simp only [bne, same, Bool.not_true, Bool.false_eq_true, ite_false] at rest
      rw [bindOk _ (setTo _ afterGuard)] at rest
      change Except.ok (ε := CheckError) ((), {s with changes := c0, events := s1.events}) = _ at rest
      cases rest
      have vars := eqVarsOfBeq same
      refine .ofScope locals rfl (fun strict => ?_) ?_ rfl rfl rfl
      · exact scalarLoopOnce (typed.strict strict) (first.runs strict live1) writes1 vars
      · have joined : s.vars.zipWith joinMay s1.vars = s.vars := vars
        have h := writes1.head
        rw [joined] at h
        exact h
    · simp only [Bool.not_eq_true] at same
      simp only [bne, same, Bool.not_false, ite_true] at rest
      rw [bindOk _ (setTo head afterGuard)] at rest
      obtain ⟨⟨⟩,c1,secondCond,rest⟩ := bind_ok rest
      have headVars : ScalarVars L R P head.vars := locals.ofLayout (first.writes live1).head.layout
      have headMode : ScalarMode head := ⟨mode.phase, mode.quiet⟩
      obtain ⟨c1Eq, headTyped⟩ := checkedScalarCond (s := head) headMode fragment headVars.noTemps
        headVars.access h avoid head.changes () c1 secondCond
      generalize c1.changes = k1 at c1Eq
      subst c1
      rw [bindOk _ (get _)] at rest
      obtain ⟨⟨⟩,s2,checked,rest⟩ := bind_ok rest
      have second := bodyStep _ s2 (headMode.changes k1) headVars checked
      rw [bindOk _ (get s2)] at rest
      have live2 : s2.live = true := by rw [second.live]; exact Bool.and_eq_true_iff.mpr ⟨liveS, falls1⟩
      simp only [live2, ite_true] at rest
      rw [bindOk _ (setTo {head with changes := k1, vars := head.vars.zipWith joinMay s2.vars} s2)] at rest
      change Except.ok (ε := CheckError)
        ((), {head with changes := k1, vars := head.vars.zipWith joinMay s2.vars, events := s1.events}) = _ at rest
      cases rest
      have writes2 := (second.writes live2).congr bodyWrites
      refine .ofScope locals rfl (fun strict => (scalarLoopTwice writes1 (headTyped.strict strict)
        (second.runs strict live2) writes2)) (writes1.head.repeat writes2.head) rfl rfl rfl

end MojoGrimoire.Soundness
