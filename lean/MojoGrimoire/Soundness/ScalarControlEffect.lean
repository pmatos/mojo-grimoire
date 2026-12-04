import MojoGrimoire.Soundness.ScalarControl
import MojoGrimoire.Soundness.ScalarWritesJoin

/-!
The interpreter follows one branch and can run a loop any number of
times. The checker joins both branch exits and may check a loop body
again. The assignment effects obtained from those body checks supply the
frame at each control-flow join, including the loop backedge.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Effects described by equal write predicates are the same effects. -/
theorem ScalarChanges.congr {f g : Name → Bool} {a b} (same : ∀ x, f x = g x)
    (changes : ScalarChanges f a b) : ScalarChanges g a b := funext same ▸ changes

/-- A frame satisfies its own initialization and vacancy requirements. -/
theorem ScalarWeaker.refl (vs : List VarState) : ScalarWeaker vs vs := by
  induction vs with
  | nil => exact .nil
  | cons _ rest ih => exact .cons ⟨rfl, rfl, rfl, id, id⟩ ih

/-- A nested block can discharge any weaker description of its outer cells. -/
theorem RunsScope.weaken {prog res before after target live body}
    (run : RunsScope prog res before after live body)
    (less : ScalarWeaker after target) : RunsScope prog res before target live body := by
  intro fuel env m calls frame
  exact (run fuel env m calls frame).weaken
    (fun _ _ result => ⟨result.1, result.2.1.weaken less, result.2.2⟩)

/-- The selected branch gives both a concrete joined frame and the set of
outer cells which either body may assign. -/
theorem scalarBranchEffects {prog res before left right c yes no f g}
    (cond : ScalarTyped before c .bool)
    (yesRuns : RunsScope prog res before left true yes) (noRuns : RunsScope prog res before right true no)
    (yesWrites : ScalarChanges f before left) (noWrites : ScalarChanges g before right) :
    let result := left.zipWith (fun v w => {joinMay v w with uninit := joinUninit v.uninit w.uninit}) right
    RunsStmt prog res before result true (.ifElse c yes no) ∧
      ScalarChanges (fun x => f x || g x) before result := by
  obtain ⟨joinL, joinR⟩ := scalarJoin_branches left right (yesWrites.layout.symm.trans noWrites.layout)
  have effects := yesWrites.branches noWrites
  exact ⟨RunsStmt.branch cond (yesRuns.weaken joinL) (noRuns.weaken joinR)
    (fun _ => by simpa using (congrArg List.length effects.layout).symm), effects⟩

/-- When the first loop head equals the incoming variables, the body
execution and its assignment effects suffice for every iteration. -/
theorem scalarLoopOnce {prog res before after c body f} (cond : ScalarTyped before c .bool)
    (run : RunsScope prog res before after true body) (effects : ScalarChanges f before after)
    (same : before.zipWith joinMay after = before) :
    RunsStmt prog res before before true (.whileLoop c body) ∧ ScalarChanges f before before := by
  have back := scalarMay_after before after effects.layout effects.full
  rw [same] at back
  exact ⟨RunsStmt.loop (.refl _) cond (run.weaken back) (.refl _) rfl, by simpa only [same] using effects.head⟩

/-- If the checker checks the body twice, the second run reestablishes
its head. A terminating loop satisfies the checker's final may-join. -/
theorem scalarLoopTwice {prog res before first second c body f}
    (initial : ScalarChanges f before first)
    (cond : ScalarTyped (before.zipWith joinMay first) c .bool)
    (run : RunsScope prog res (before.zipWith joinMay first) second true body)
    (again : ScalarChanges f (before.zipWith joinMay first) second) :
    let result := (before.zipWith joinMay first).zipWith joinMay second
    RunsStmt prog res before result true (.whileLoop c body) ∧ ScalarChanges f before result := by
  have enter := scalarMay_before before first initial.layout
  have back := initial.head.backedge again
  have leave := scalarMay_before _ _ again.layout
  have effects := initial.head.repeat again.head
  exact ⟨RunsStmt.loop enter cond (run.weaken back) leave
    (by simpa using (congrArg List.length effects.layout).symm), effects⟩

end MojoGrimoire.Soundness
