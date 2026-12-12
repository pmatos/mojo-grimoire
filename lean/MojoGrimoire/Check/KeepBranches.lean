import MojoGrimoire.Check.ElaborationFrame
import MojoGrimoire.Check.ElaborationTypeRead

/-!
A conditional and a loop keep the record of a variable that their test and
blocks keep. Joining two states that agree on a variable keeps it, since
joining a record with itself changes nothing. The drops proof of #34 step 5
(`34-5d-drops`) and #35 step 3 use these facts as they are.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

/-- Adding uninitialized paths that the list already covers changes nothing. -/
theorem joinUninit_of_subset (parts remaining : List Path) (subset : remaining ⊆ parts) :
    joinUninit parts remaining = parts := by
  induction remaining with
  | nil => rfl
  | cons p rest ih =>
    have covered : parts.any (·.isPrefixOf p) = true := List.any_eq_true.mpr
      ⟨p, subset (.head _), List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)⟩
    have same : uninitialize parts p = parts := by simp [uninitialize, covered]
    change joinUninit (uninitialize parts p) rest = parts
    rw [same]
    exact ih (fun _ mem => subset (.tail _ mem))

/-- Joining a record with itself gives the record. -/
theorem joinMay_self (v : VarState) : joinMay v v = v := by
  cases v
  simp [joinMay, union, joinUninit_of_subset _ _ (fun _ h => h)]

/-- Merging two lists of records aligned by name, with a merge that keeps
the first name and is the identity on equal records, keeps the first
record of a name on which the lists agree. -/
theorem find_zip_same {left right : List VarState} {x : Name}
    {merge : VarState → VarState → VarState}
    (aligned : left.map VarState.name = right.map VarState.name)
    (keepName : ∀ a b, (merge a b).name = a.name)
    (identity : ∀ a, merge a a = a)
    (same : left.find? (·.name == x) = right.find? (·.name == x)) :
    (left.zipWith merge right).find? (·.name == x) = left.find? (·.name == x) := by
  induction left generalizing right with
  | nil => rfl
  | cons a rest ih =>
    cases right with
    | nil => cases aligned
    | cons b tail =>
      obtain ⟨head, remainder⟩ := List.cons.inj aligned
      by_cases named : a.name = x
      · have equal : a = b := by simpa [← head, named] using same
        subst b
        simp [identity, named]
      · rw [List.zipWith_cons_cons]
        simpa [keepName, named] using ih remainder (by simpa [← head, named] using same)

/-- A join keeps the visible record when its inputs agree on that record
and their lists of variables line up by name. -/
theorem joinStates_keeps_visible {a b : State} {x : Name}
    (aligned : a.vars.map VarState.name = b.vars.map VarState.name)
    (same : visible x a = visible x b) : visible x (joinStates a b) = visible x a := by
  unfold joinStates
  split
  · exact same.symm
  split
  · rfl
  refine find_zip_same (merge := fun v w => {joinMay v w with
    uninit := joinUninit v.uninit w.uninit}) aligned (fun _ _ => rfl) ?_ same
  intro v
  simp [joinMay_self, joinUninit_of_subset _ _ (fun _ h => h)]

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
      .ok ((), {a with events := b.events, breaks := b.breaks, continues := b.continues}) := rfl
  intro s result out ran
  rw [checkStmt] at ran
  obtain ⟨_, afterTest, testRan, rest⟩ := bind_success ran
  rw [bind_value (getState afterTest), bind_value (StateT.run_set _ _)] at rest
  obtain ⟨⟨⟩, afterYes, yesRan, rest⟩ := bind_success rest
  rw [bind_value (getState afterYes), bind_value (restore (afterTest.taking test false) afterYes)] at rest
  obtain ⟨⟨⟩, afterNo, noRan, rest⟩ := bind_success rest
  rw [bind_value (getState afterNo), restore] at rest
  cases rest
  have yesSame := yesKeeps _ _ _ yesRan
  have noSame := noKeeps _ _ _ noRan
  change visible x afterNo = visible x afterTest at noSame
  have sameNames := aligned (afterTest.taking test true)
    {afterTest.taking test false with events := afterYes.events, breaks := afterYes.breaks, continues := afterYes.continues}
    afterYes afterNo rfl yesRan noRan
  have joined := joinStates_keeps_visible sameNames (yesSame.trans noSame.symm)
  exact joined.trans (yesSame.trans (testKeeps _ _ afterTest testRan))

/-- Joining a state's records with records aligned by name that agree on a
variable keeps that variable's record. -/
theorem visible_joinMay {a b : State} {x : Name}
    (aligned : a.vars.map VarState.name = b.vars.map VarState.name)
    (same : visible x a = visible x b) :
    visible x {a with vars := a.vars.zipWith joinMay b.vars} = visible x a :=
  find_zip_same aligned (fun _ _ => rfl) joinMay_self same

/-- The check of what a loop's body leaves reads the state. -/
theorem checkLoop_readonly (before after : State) : ReadOnly (checkLoop before after) := by
  unfold checkLoop flowCheck flowCheckAt
  refine Preserves.get.bind fun _ => ?_
  split
  · split
    · exact Preserves.bind (Preserves.loop _ _ _ fun _ _ _ => by
        dsimp only
        split
        · exact (Preserves.throw _).bind fun _ => Preserves.pure _
        · exact Preserves.pure _) fun _ => Preserves.pure _
    · exact Preserves.pure _
  · exact Preserves.pure _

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
  rw [bind_value (getState afterTest), bind_value (StateT.run_set _ _)] at rest
  obtain ⟨⟨⟩, afterBody, bodyRan, rest⟩ := bind_success rest
  rw [bind_value (getState afterBody)] at rest
  obtain ⟨⟨⟩, afterCheck, loopRan, rest⟩ := bind_success rest
  have same : afterCheck = afterBody := checkLoop_readonly _ _ _ _ _ loopRan
  subst same
  have afterTestVisible := testKeeps _ _ afterTest testRan
  have afterBodyVisible := bodyKeeps _ _ _ bodyRan
  let head : State := { s with
    vars := s.vars.zipWith joinMay afterCheck.vars
    stale := union s.stale afterCheck.stale
    interior := union s.interior afterCheck.interior }
  have headVisible : visible x head = visible x s :=
    visible_joinMay ((testNames _ _ testRan).trans (bodyNames (afterTest.taking test true) _ bodyRan))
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
