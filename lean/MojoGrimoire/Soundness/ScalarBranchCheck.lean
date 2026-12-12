import MojoGrimoire.Soundness.ScalarWhileCheck

/-!
The exit of a branch contributes to the continuation exactly if the
condition can select it and its block can finish. Each reachable arm
starts with the same variables, whatever the condition's effects.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck ScalarCheck

/-- Beside a branch `dead` that never finishes, the other branch `kept`
finishes exactly when the branch statement does, and its writes are the
statement's. -/
theorem keptBranch {L R : List Name} {P : List (Name × Ty)} {prog res dead kept c d k} {s : Check.State} {exit kexit : Check.State}
    (gone : CheckedScalarScope prog L R P res dead (s.taking c d) exit)
    (stays : CheckedScalarScope prog L R P res kept (s.taking c k) kexit)
    (never : exit.live = false) :
    kexit.live = (s.live && (canTake c d && fallsBlock dead || canTake c k && fallsBlock kept)) ∧
      (kexit.live = true → ∀ x, scalarWritesBlock R x kept =
        ((canTake c d && fallsBlock dead && scalarWritesBlock R x dead) ||
         (canTake c k && fallsBlock kept && scalarWritesBlock R x kept))) := by
  have l := gone.live
  have r := stays.live
  simp only [State.taking, Bool.and_assoc] at l r
  rw [never] at l
  constructor
  · rw [r]
    cases hs : s.live with
    | false => rfl
    | true => rw [hs, Bool.true_and] at l; simp [← l]
  · intro h x
    rw [h] at r
    obtain ⟨hs, hk⟩ := Bool.and_eq_true_iff.mp r.symm
    rw [hs, Bool.true_and] at l
    rw [← l, hk]
    simp

/-- A branch that never finishes leaves the other branch's exit as the
join. -/
theorem branchOneDead {L R : List Name} {P : List (Name × Ty)} {prog res s c yes no} {left right : Check.State}
    (typed : ScalarTypedAs prog (Strict s) s.vars c .bool)
    (one : CheckedScalarScope prog L R P res yes (s.taking c true) left)
    (two : CheckedScalarScope prog L R P res no (s.taking c false) right)
    (deadL : left.live = false) :
    CheckedScalarStmt prog L R P res (.ifElse c yes no) s right := by
  have kept := keptBranch one two deadL
  have names : right.live = true → right.vars.map VarState.name = s.vars.map VarState.name :=
    fun h => (layout_names (two.writes h).layout).symm
  refine ⟨fun strict => ?_, fun h => ⟨[], _, rfl, (two.writes h).congr (kept.2 h)⟩, two.vars, kept.1,
    two.phase, two.quiet⟩
  have run := RunsStmt.branch (typed.strict strict) (fun h => (one.runs (strict.taking h) deadL).dead right.vars false)
    (fun h => two.run (strict.taking h)) (fun h => names (by simpa using h))
  simpa using run

/-- When the else branch never finishes, the join is the then branch's exit. -/
theorem branchOtherDead {L R : List Name} {P : List (Name × Ty)} {prog res s c yes no} {left right : Check.State}
    (typed : ScalarTypedAs prog (Strict s) s.vars c .bool)
    (one : CheckedScalarScope prog L R P res yes (s.taking c true) left)
    (two : CheckedScalarScope prog L R P res no (s.taking c false) right)
    (deadR : right.live = false) :
    CheckedScalarStmt prog L R P res (.ifElse c yes no) s left := by
  have kept := keptBranch two one deadR
  have names : left.live = true → left.vars.map VarState.name = s.vars.map VarState.name :=
    fun h => (layout_names (one.writes h).layout).symm
  refine ⟨fun strict => ?_, fun h => ⟨[], _, rfl, (one.writes h).congr fun x =>
      (kept.2 h x).trans (Bool.or_comm _ _)⟩, one.vars, kept.1.trans (by rw [Bool.or_comm]; rfl),
    one.phase, one.quiet⟩
  have run := RunsStmt.branch (typed.strict strict) (fun h => one.run (strict.taking h))
    (fun h => (two.runs (strict.taking h) deadR).dead left.vars false) (fun h => names (by simpa using h))
  simpa using run

/-- The checker's record of events, and what the `break` and `continue`
statements of a loop around leave, take no part in a statement's
certificate. -/
theorem CheckedScalarStmt.events {L R : List Name} {P : List (Name × Ty)} {prog res stmt s t} (checked : CheckedScalarStmt prog L R P res stmt s t)
    (e : List InstEvent) (b c : Option LoopEdge) :
    CheckedScalarStmt prog L R P res stmt s {t with events := e, breaks := b, continues := c} :=
  ⟨checked.run, checked.writes, checked.vars, checked.live, checked.phase, checked.quiet⟩

/-- Successful checking of both branches joins their scalar effects and
frames. A branch that never finishes takes no part in the join. -/
theorem checkedBranchStmt {L R : List Name} {P : List (Name × Ty)} {prog sig res s s' c yes no} (mode : ScalarMode s)
    (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars) (cond : opExpr prog P c = true)
    (avoid : opListUses prog L R c = true)
    (thenStep : ∀ a b : Check.State, ScalarMode a → ScalarVars L R P a.vars →
      (checkScope prog sig yes).run a = .ok ((),b) → CheckedScalarScope prog L R P res yes a b)
    (elseStep : ∀ a b : Check.State, ScalarMode a → ScalarVars L R P a.vars →
      (checkScope prog sig no).run a = .ok ((),b) → CheckedScalarScope prog L R P res no a b)
    (ok : (checkStmt prog sig (.ifElse c yes no)).run s = .ok ((),s')) :
    CheckedScalarStmt prog L R P res (.ifElse c yes no) s s' := by
  have get (t : Check.State) : (MonadState.get : CheckM State).run t = .ok (t,t) := rfl
  rw [checkStmt] at ok
  obtain ⟨⟨⟩,s0,condition,rest⟩ := bind_ok ok
  obtain ⟨same, typed⟩ := checkedScalarCond mode fragment locals.noTemps locals.access cond avoid
    s.changes () s0 condition
  generalize s0.changes = c0 at same
  subst s0
  rw [bindOk _ (get _), bindOk _ (StateT.run_set _ _)] at rest
  obtain ⟨⟨⟩,left,hy,rest⟩ := bind_ok rest
  have one' := thenStep ({s with changes := c0}.taking c true) left ⟨mode.phase, mode.quiet⟩ locals hy
  have one : CheckedScalarScope prog L R P res yes (s.taking c true) left :=
    ⟨one'.run, one'.writes, one'.vars, one'.live, one'.phase, one'.quiet⟩
  let start := {s.taking c false with changes := c0, events := left.events, breaks := left.breaks,
                                      continues := left.continues}
  have restore : (restoreKeeping ({s with changes := c0}.taking c false)).run left = .ok ((),start) := rfl
  rw [bindOk _ (get left), bindOk _ restore] at rest
  obtain ⟨⟨⟩,right,hn,rest⟩ := bind_ok rest
  have two' := elseStep start right ⟨mode.phase, mode.quiet⟩ locals hn
  have two : CheckedScalarScope prog L R P res no (s.taking c false) right :=
    ⟨two'.run, two'.writes, two'.vars, two'.live, two'.phase, two'.quiet⟩
  rw [bindOk _ (get right)] at rest
  change Except.ok (ε := CheckError) ((), {joinStates left right with events := right.events,
                                                                      breaks := right.breaks, continues := right.continues}) = _ at rest
  cases rest
  unfold joinStates
  cases liveL : left.live with
  | false =>
    simp only [Bool.not_false, ite_true]
    exact (branchOneDead typed one two liveL).events _ _ _
  | true =>
    cases liveR : right.live with
    | false =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      exact (branchOtherDead typed one two liveR).events _ _ _
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have a := one.live
      have b := two.live
      simp only [State.taking, Bool.and_assoc, liveL, liveR] at a b
      obtain ⟨liveS, fallsY⟩ := Bool.and_eq_true_iff.mp a.symm
      have fallsN := (Bool.and_eq_true_iff.mp b.symm).2
      have through : falls (.ifElse c yes no) = true := by simp [falls, fallsY]
      have same : ∀ x, (scalarWritesBlock R x yes || scalarWritesBlock R x no) =
          scalarWrites R x (.ifElse c yes no) := by
        intro x; simp [scalarWrites, fallsY, fallsN]
      have takeY := (Bool.and_eq_true_iff.mp fallsY).1
      have takeN := (Bool.and_eq_true_iff.mp fallsN).1
      have writes := ((one.writes liveL).branches (two.writes liveR)).congr same
      exact .ofScope locals through (fun strict => (scalarBranchEffects (typed.strict strict)
        (one.runs (strict.taking takeY) liveL) (two.runs (strict.taking takeN) liveR) (one.writes liveL) (two.writes liveR)))
        writes liveS.symm one.phase one.quiet

end MojoGrimoire.Soundness
