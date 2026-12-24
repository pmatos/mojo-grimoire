import MojoGrimoireProofs.Check.ElaborationFrame
import MojoGrimoireProofs.Check.ElaborationTypeRead

/-!
A conditional and a loop keep the record of a variable that their test and
blocks keep. Joining two states that agree on a variable keeps it, since
joining a record with itself changes nothing. The drops proof of #34 step 5
(`34-5d-drops`) and #35 step 3 use these facts as they are.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

/-- A conditional keeps the visible record if checking its test and each
arm keeps it and the checked arms return variable lists aligned by name. -/
theorem checkIf_keeps_visible (prog : Program) (sig : FunDecl) (test : Expr)
    (yes no : List Stmt) (x : Name) (testKeeps : Keeps x (checkCond prog test))
    (yesKeeps : Keeps x (checkScope prog sig yes))
    (noKeeps : Keeps x (checkScope prog sig no))
    (aligned : ∀ a b a' b', a.vars = b.vars →
      (checkScope prog sig yes).run a = .ok ((), a') →
      (checkScope prog sig no).run b = .ok ((), b') →
      a'.vars.map VarState.name = b'.vars.map VarState.name) :
    Keeps x (checkStmt prog sig (.ifElse test yes no)) := by
  have getState (s : State) : (get : CheckM State).run s = .ok (s, s) := rfl
  have restore (a b : State) : (restoreKeeping a).run b =
      .ok ((), {a with events := b.events, breaks := b.breaks, continues := b.continues, failures := b.failures}) := rfl
  intro s result out ran
  rw [checkStmt] at ran
  obtain ⟨_, afterTest, testRan, rest⟩ := bind_success ran
  rw [bind_value (getState afterTest)] at rest
  obtain ⟨⟨⟩, afterYes, yesRan, rest⟩ := bind_success rest
  rw [bind_value (getState afterYes), bind_value (restore afterTest afterYes)] at rest
  obtain ⟨⟨⟩, afterNo, noRan, rest⟩ := bind_success rest
  rw [bind_value (getState afterNo), restore] at rest
  cases rest
  have yesSame := yesKeeps _ _ _ yesRan
  have noSame := noKeeps _ _ _ noRan
  change visible x afterNo = visible x afterTest at noSame
  have sameNames := aligned afterTest
    {afterTest with events := afterYes.events, breaks := afterYes.breaks, continues := afterYes.continues}
    afterYes afterNo rfl yesRan noRan
  have joined := joinStates_keeps_visible sameNames (yesSame.trans noSame.symm)
  exact joined.trans (yesSame.trans (testKeeps _ _ _ testRan))

/-- A loop keeps the visible record if checking its test and body keeps
that record and the names of all the variables. -/
theorem checkWhile_keeps_visible (prog : Program) (sig : FunDecl) (test : Expr)
    (body : List Stmt) (x : Name) (free : blockOwnExits body = false)
    (testKeeps : Keeps x (checkCond prog test))
    (bodyKeeps : Keeps x (checkScope prog sig body))
    (testNames : ∀ a b, (checkCond prog test).run a = .ok ((), b) →
      a.vars.map VarState.name = b.vars.map VarState.name)
    (bodyNames : ∀ a b, (checkScope prog sig body).run a = .ok ((), b) →
      a.vars.map VarState.name = b.vars.map VarState.name) :
    Keeps x (checkStmt prog sig (.whileLoop test body)) := by
  have getState (s : State) : (get : CheckM State).run s = .ok (s, s) := rfl
  have setState (a b : State) : (set a : CheckM PUnit).run b = .ok (.unit, a) := rfl
  intro s result out ran
  rw [checkStmt, ite_eq_right_of_eq_false _ _ (show (blockOwnExits body = true) = False by simp [free]),
    bind_value (getState s)] at ran
  obtain ⟨⟨⟩, afterTest, testRan, rest⟩ := bind_success ran
  rw [bind_value (getState afterTest)] at rest
  obtain ⟨⟨⟩, afterBody, bodyRan, rest⟩ := bind_success rest
  rw [bind_value (getState afterBody)] at rest
  obtain ⟨⟨⟩, afterCheck, loopRan, rest⟩ := bind_success rest
  have same : afterCheck = afterBody := checkLoop_readonly _ _ _ _ _ loopRan
  subst same
  have afterTestVisible := testKeeps _ _ _ testRan
  have afterBodyVisible := bodyKeeps _ _ _ bodyRan
  let head : State := { s with
    vars := s.vars.zipWith joinMay afterCheck.vars
    stale := union s.stale afterCheck.stale
    interior := union s.interior afterCheck.interior }
  have headVisible : visible x head = visible x s :=
    visible_joinMay ((testNames _ _ testRan).trans (bodyNames _ _ bodyRan))
      (afterBodyVisible.trans afterTestVisible).symm
  dsimp only at rest
  split at rest
  · rw [bind_value (setState head afterCheck)] at rest
    obtain ⟨_, again, againRan, rest⟩ := bind_success rest
    rw [bind_value (getState again)] at rest
    obtain ⟨⟨⟩, later, laterRan, rest⟩ := bind_success rest
    rw [bind_value (getState later), bind_value (setState _ later)] at rest
    cases rest
    change visible x (if later.live then {again with vars := again.vars.zipWith joinMay later.vars}
      else again) = _
    have againVisible := testKeeps _ _ _ againRan
    have laterVisible := bodyKeeps _ _ _ laterRan
    split
    · exact (visible_joinMay (bodyNames _ _ laterRan) laterVisible.symm).trans
        (againVisible.trans headVisible)
    · exact againVisible.trans headVisible
  · rw [bind_value (setState afterTest afterCheck)] at rest
    cases rest
    exact afterTestVisible

end MojoGrimoire.Check.Untouched
