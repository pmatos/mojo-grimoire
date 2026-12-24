import MojoGrimoireProofs.Soundness.StatementRefs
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
  quiet : errorEdges after = errorEdges before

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
  rw [bindOk _ (get _), bindOk _ (setTo _ _)] at rest
  obtain ⟨⟨⟩,s1,checkBody,rest⟩ := bind_ok rest
  have opened (t : Check.State) (same : t.phantom = s.phantom) (b : Bool) : t.taking c b = t.taken c b :=
    State.taking_eq (same.trans (errorEdges_quiet mode.quiet).2.2.2) (opExpr_uncaught h) b
  simp only [opened] at checkBody
  have first := bodyStep _ _ ((mode.changes c0).taken c true) locals checkBody
  have tries1 : s1.tries = s.tries := (Prod.mk.inj (Prod.mk.inj first.quiet).2).1
  have liveHead := first.live
  change s1.live = ((s.live && canTake c true) && fallsBlock body) at liveHead
  rw [bindOk _ (get s1)] at rest
  obtain ⟨⟨⟩,afterGuard,-,rest⟩ := bind_ok rest
  let head : State := { s with
    vars := s.vars.zipWith joinMay s1.vars
    stale := union s.stale s1.stale }
  cases live1 : s1.live with
  | false =>
    simp only [live1, Bool.false_and, Bool.false_eq_true, ite_false] at rest
    change Except.ok (ε := CheckError) ((), {({s with changes := c0, tries := s1.tries} : State).taking c false with
      events := s1.events}) = _ at rest
    simp only [opened] at rest
    cases rest
    have dead : (s.live && canTake c true) = true → fallsBlock body = false := by
      intro h; rw [live1, h, Bool.true_and] at liveHead; exact liveHead.symm
    refine ⟨fun strict => ?_, fun h => ?_, locals, rfl, rfl, by simp [errorEdges, State.taken, tries1]⟩
    · change RunsStmt prog res s.vars s.vars (s.live && canTake c false) _
      rw [strict.1, Bool.true_and]
      exact RunsStmt.loop (.refl _) (typed.strict strict)
        (fun taken => (first.runs (Strict.taken (s := {s with changes := c0}) strict taken) live1).dead s.vars false) (.refl _)
    · refine ⟨[], _, rfl, (ScalarChanges.unchanged _).congr fun x => ?_⟩
      have live : s.live = true := (Bool.and_eq_true_iff.mp h).1
      cases taken : canTake c true with
      | false => simp [scalarWrites, taken]
      | true => simp [scalarWrites, dead (by simp [live, taken])]
  | true =>
    rw [live1] at liveHead
    obtain ⟨liveTaken, falls1⟩ := Bool.and_eq_true_iff.mp liveHead.symm
    obtain ⟨liveS, taken⟩ := Bool.and_eq_true_iff.mp liveTaken
    have strictTaken (strict : Strict s) (k : ChangeLog) : Strict (({s with changes := k} : State).taken c true) :=
      Strict.taken (s := {s with changes := k}) strict taken
    have bodyWrites : ∀ x, scalarWritesBlock R x body = scalarWrites R x (.whileLoop c body) := by
      intro x; simp [scalarWrites, falls1, taken]
    simp only [live1, Bool.true_and] at rest
    have writes1 := (first.writes live1).congr bodyWrites
    change ((if (head != s) = true then _ else _) : CheckM Unit).run afterGuard = _ at rest
    by_cases same : (head == s) = true
    · simp only [bne, same, Bool.not_true, Bool.false_eq_true, ite_false] at rest
      change Except.ok (ε := CheckError) ((), {({s with changes := c0, tries := s1.tries} : State).taking c false with
        events := s1.events}) = _ at rest
      simp only [opened] at rest
      cases rest
      have vars := eqVarsOfBeq same
      refine ⟨fun strict => ?_, fun _ => ⟨[], _, rfl, ?_⟩, locals, rfl, rfl, by simp [errorEdges, State.taken, tries1]⟩
      · change RunsStmt prog res s.vars s.vars (s.live && canTake c false) _
        rw [strict.1, Bool.true_and]
        exact scalarLoopOnce (typed.strict strict) (first.runs (strictTaken strict c0) live1) writes1 vars
      · have joined : s.vars.zipWith joinMay s1.vars = s.vars := vars
        have h : ScalarChanges _ s.vars (s.vars.zipWith joinMay s1.vars) := writes1.head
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
      have tries2 : s2.tries = s.tries := (Prod.mk.inj (Prod.mk.inj second.quiet).2).1
      rw [bindOk _ (get s2)] at rest
      have live2 : s2.live = true := by rw [second.live]; exact Bool.and_eq_true_iff.mpr ⟨liveS, falls1⟩
      simp only [live2, ite_true] at rest
      change Except.ok (ε := CheckError)
        ((), {({head with changes := k1, vars := head.vars.zipWith joinMay s2.vars,
                          tries := joinTries s1.tries s2.tries} : State).taking c false with events := s1.events}) = _ at rest
      simp only [opened, show head.phantom = s.phantom from rfl] at rest
      cases rest
      have writes2 := (second.writes live2).congr bodyWrites
      have writes := writes1.head.repeat writes2.head
      have none : s.tries = [] := (errorEdges_quiet mode.quiet).2.1
      refine ⟨fun strict => ?_, fun _ => ⟨[], _, rfl, writes⟩, locals.ofLayout writes.layout, rfl, rfl,
        by simp [errorEdges, State.taken, tries1, tries2, none, joinTries, head]⟩
      change RunsStmt prog res s.vars _ (s.live && canTake c false) _
      rw [strict.1, Bool.true_and]
      exact scalarLoopTwice writes1 (headTyped.strict strict) (second.runs strict live2) writes2

end MojoGrimoire.Soundness
