import MojoGrimoire.Soundness.ScalarScope

/-!
Scalar branch and loop execution follows the Boolean value of the
condition. Each iteration starts with the loop head's invariant, runs
in its own local scope, and uses the remaining fuel for the next test.
Neither changes a cell that the outer variables do not name, and a
`return` inside either leaves it early.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A nested block returns to the incoming environment, with any changes
it made to the outer cells, when every function is safe to call with less
fuel. It finishes only if `live` holds, and returns a value of the type
`res`. -/
def RunsScope (prog : Program) (res : Ty) (before after : List VarState) (live : Bool)
    (body : List Stmt) : Prop :=
  ∀ fuel env m, SafeCalls prog fuel → ScalarFrame m.store before env →
    Executes (execBlock prog fuel false env body) m
      (fun _ store => live = true ∧ ScalarFrame store after env ∧ Confined env env m.store store)
      (ReturnPost res env m.store)

/-- Forget nested locals and any path information lost at the join. -/
theorem RunsBlock.scoped {prog res before after joined live body}
    (run : RunsBlock prog res before after live body)
    (join : ScalarWeaker (after.drop (after.length - before.length)) joined) :
    RunsScope prog res before joined live body := by
  intro fuel env m calls frame
  exact (run fuel env m calls frame).weaken fun _ _ done =>
    ⟨done.1, done.2.exit.weaken join, done.2.confined.scope⟩

/-- A block that never finishes satisfies every description of its exit. -/
theorem RunsScope.dead {prog res before after body} (run : RunsScope prog res before after false body)
    (other : List VarState) (live : Bool) : RunsScope prog res before other live body := by
  intro fuel env m calls frame
  exact (run fuel env m calls frame).weaken fun _ _ done => nomatch done.1

/-- A scalar condition evaluates to a Boolean, at each budget where it finishes. -/
theorem scalarCondition {vars env m c} (frame : ScalarFrame m.store vars env) (prog : Program)
    (condition : ScalarTyped vars c .bool) (fuel : Nat) :
    ∃ b, ReadOnly (evalExpr prog fuel env c) m (.bool b) := by
  obtain ⟨v, typed, value⟩ := (frame.eval prog condition).value fuel
  cases typed with | bool b => exact ⟨b, value⟩

/-- Either branch leaves the same outer checker frame after the join. The
branch statement finishes only if one of its branches may. -/
theorem RunsStmt.branch {prog res before after c yes no liveYes liveNo}
    (condition : ScalarTyped before c .bool)
    (thenRuns : RunsScope prog res before after liveYes yes)
    (elseRuns : RunsScope prog res before after liveNo no)
    (length : (liveYes || liveNo) = true → after.length = before.length) :
    RunsStmt prog res before after (liveYes || liveNo) (.ifElse c yes no) := by
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have calls := calls.mono (Nat.le_succ n)
    obtain ⟨b, test⟩ := scalarCondition frame prog condition n
    apply Executes.nested 1
    apply test.bindExec
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · apply ((elseRuns n env m calls frame).nested 1).bind
      intro _ state done
      have live : (liveYes || liveNo) = true := by simp [done.1]
      exact Executes.pure ⟨live, ScopePost.same done.2.1 (length live) done.2.2⟩
    · apply ((thenRuns n env m calls frame).nested 1).bind
      intro _ state done
      have live : (liveYes || liveNo) = true := by simp [done.1]
      exact Executes.pure ⟨live, ScopePost.same done.2.1 (length live) done.2.2⟩

/-- The interpreter's loop worker can run any number of iterations. The
backedge reestablishes the head frame used for the next condition. -/
theorem execScalarWhile {prog res head c body live} (condition : ScalarTyped head c .bool)
    (bodyRuns : RunsScope prog res head head live body) (fuel : Nat) (env : Env)
    (m : Machine) (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store head env) :
    Executes (execWhile prog fuel false env c body) m (fun env' store =>
      env' = env ∧ ScalarFrame store head env' ∧ Confined env env m.store store)
      (ReturnPost res env m.store) := by
  induction fuel generalizing m with
  | zero => exact Executes.out m _
  | succ n ih =>
    have calls := calls.mono (Nat.le_succ n)
    obtain ⟨b, test⟩ := scalarCondition frame prog condition n
    rw [execWhile]
    apply test.bindExec
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · exact Executes.pure ⟨rfl, frame, Confined.refl env m.store⟩
    · apply (bodyRuns n env m calls frame).bind
      intro _ state done
      apply (ih state calls done.2.1).mono
      · rintro _ store ⟨rfl, last, confined⟩
        exact ⟨rfl, last, done.2.2.trans confined⟩
      · exact fun _ _ ret => ⟨ret.1, done.2.2.trans ret.2⟩

/-- A loop's initial entry and every later iteration satisfy its head
invariant. Its outer scope after termination satisfies the exit state. -/
theorem RunsStmt.loop {prog res before head after c body live} (entry : ScalarWeaker before head)
    (condition : ScalarTyped head c .bool) (bodyRuns : RunsScope prog res head head live body)
    (exit : ScalarWeaker head after) (length : after.length = before.length) :
    RunsStmt prog res before after true (.whileLoop c body) := by
  intro fuel env m calls pre
  have frame := pre.weaken entry
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have calls := calls.mono (Nat.le_succ n)
    obtain ⟨b, test⟩ := scalarCondition frame prog condition n
    apply Executes.nested 1
    apply Executes.nested 1
    apply test.bindExec
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · exact Executes.pure ⟨by trivial, ScopePost.same (frame.weaken exit) length (Confined.refl env m.store)⟩
    · apply (bodyRuns n env m calls frame).bind
      intro _ state done
      apply (execScalarWhile condition bodyRuns n env state calls done.2.1).mono
      · rintro _ store ⟨rfl, last, confined⟩
        exact ⟨by trivial, ScopePost.same (last.weaken exit) length (done.2.2.trans confined)⟩
      · exact fun _ _ ret => ⟨ret.1, done.2.2.trans ret.2⟩

end MojoGrimoire.Soundness
