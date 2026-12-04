import MojoGrimoire.Soundness.ScalarScope

/-!
Scalar branch and loop execution follows the Boolean value of the
condition. Each iteration starts with the loop head's invariant, runs
in its own local scope, and uses the remaining fuel for the next test.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A nested block returns to the incoming environment, with any changes
it made to the outer cells. -/
def RunsScope (prog : Program) (before after : List VarState) (body : List Stmt) : Prop :=
  ∀ fuel refs env m, ScalarFrame m.store before env →
    Executes (execBlock prog fuel refs env body) m (fun _ store => ScalarFrame store after env)

/-- Forget nested locals and any path information lost at the join. -/
theorem RunsBlock.scoped {prog before after joined body} (run : RunsBlock prog before after body)
    (join : ScalarWeaker (after.drop (after.length - before.length)) joined) :
    RunsScope prog before joined body := by
  intro fuel refs env m frame
  exact (run fuel refs env m frame).weaken fun _ _ done => done.exit.weaken join

/-- A scalar condition evaluates to a Boolean, at each budget where it finishes. -/
theorem scalarCondition {vars env m c} (frame : ScalarFrame m.store vars env) (prog : Program)
    (condition : ScalarTyped vars c .bool) (fuel : Nat) :
    ∃ b, ReadOnly (evalExpr prog fuel env c) m (.bool b) := by
  obtain ⟨v, typed, value⟩ := (frame.eval prog condition).value fuel
  cases typed with | bool b => exact ⟨b, value⟩

/-- Either branch leaves the same outer checker frame after the join. -/
theorem RunsStmt.branch {prog before after c yes no} (condition : ScalarTyped before c .bool)
    (thenRuns : RunsScope prog before after yes) (elseRuns : RunsScope prog before after no)
    (length : after.length = before.length) : RunsStmt prog before after (.ifElse c yes no) := by
  intro fuel refs env m frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    obtain ⟨b, test⟩ := scalarCondition frame prog condition n
    apply Executes.nested 1
    apply test.bindExec
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · apply ((elseRuns n refs env m frame).nested 1).bind
      exact fun _ state done => Executes.pure (ScopePost.same done length)
    · apply ((thenRuns n refs env m frame).nested 1).bind
      exact fun _ state done => Executes.pure (ScopePost.same done length)

/-- The interpreter's loop worker can run any number of iterations. The
backedge reestablishes the head frame used for the next condition. -/
theorem execScalarWhile {prog head c body} (condition : ScalarTyped head c .bool)
    (bodyRuns : RunsScope prog head head body) (fuel : Nat) (refs : Bool) (env : Env)
    (m : Machine) (frame : ScalarFrame m.store head env) :
    Executes (execWhile prog fuel refs env c body) m (fun env' store =>
      env' = env ∧ ScalarFrame store head env') := by
  induction fuel generalizing m with
  | zero => exact Executes.out m _
  | succ n ih =>
    obtain ⟨b, test⟩ := scalarCondition frame prog condition n
    rw [execWhile]
    apply test.bindExec
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · exact Executes.pure ⟨rfl, frame⟩
    · apply (bodyRuns n refs env m frame).bind
      exact fun _ state done => ih state done

/-- A loop's initial entry and every later iteration satisfy its head
invariant. Its outer scope after termination satisfies the exit state. -/
theorem RunsStmt.loop {prog before head after c body} (entry : ScalarWeaker before head)
    (condition : ScalarTyped head c .bool) (bodyRuns : RunsScope prog head head body)
    (exit : ScalarWeaker head after) (length : after.length = before.length) :
    RunsStmt prog before after (.whileLoop c body) := by
  intro fuel refs env m pre
  have frame := pre.weaken entry
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    obtain ⟨b, test⟩ := scalarCondition frame prog condition n
    apply Executes.nested 1
    apply Executes.nested 1
    apply test.bindExec
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · exact Executes.pure (ScopePost.same (frame.weaken exit) length)
    · apply (bodyRuns n refs env m frame).bind
      intro _ state done
      apply (execScalarWhile condition bodyRuns n refs env state done).weaken
      rintro _ store ⟨rfl, last⟩
      exact ScopePost.same (last.weaken exit) length

end MojoGrimoire.Soundness
