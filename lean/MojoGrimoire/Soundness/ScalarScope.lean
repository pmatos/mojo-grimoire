import MojoGrimoire.Soundness.ScalarPrint
import MojoGrimoire.Soundness.ScalarWeaker

/-!
Scalar blocks grow their local environment at the front. Leaving a branch
or loop body discards exactly those new bindings. Outer cells still
reflect assignments performed inside the nested scope.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- After a block the original environment is a suffix. The number of
extra bindings matches the new variables in the checker. -/
structure ScopePost (before after : List VarState) (env result : Env) (store : Array Value) : Prop where
  frame : ScalarFrame store after result
  locals : ∃ new : Env, result = new ++ env ∧ after.length = new.length + before.length

/-- No new binding was introduced by this operation. -/
theorem ScopePost.same {before after : List VarState} {env store}
    (frame : ScalarFrame store after env) (length : after.length = before.length) :
    ScopePost before after env env store := ⟨frame, [], rfl, by simpa using length⟩

/-- A new declaration pushes precisely one local binding. -/
theorem ScopePost.decl {vars : List VarState} {v env b store}
    (frame : ScalarFrame store (v :: vars) (b :: env)) : ScopePost vars (v :: vars) env (b :: env) store :=
  ⟨frame, [b], rfl, by simp [Nat.add_comm]⟩

/-- Two successive parts of a block extend the same environment in order. -/
theorem ScopePost.then_ {before mid after env middle final t u}
    (left : ScopePost before mid env middle t) (right : ScopePost mid after middle final u) :
    ScopePost before after env final u := by
  obtain ⟨xs, one, lenOne⟩ := left.locals
  obtain ⟨ys, two, lenTwo⟩ := right.locals
  exact ⟨right.frame, ys ++ xs, by simp [two, one], by simp [lenTwo, lenOne, Nat.add_assoc]⟩

/-- Removing the block's local variables retains the updated cells of the outer variables. -/
theorem ScopePost.exit {before after env result store} (done : ScopePost before after env result store) :
    ScalarFrame store (after.drop (after.length - before.length)) env := by
  obtain ⟨new, eq, length⟩ := done.locals
  have trim := done.frame.drop (after.length - before.length)
  simpa [eq, length] using trim

/-- All-budget block execution including the shape of the environment at exit. -/
def RunsBlock (prog : Program) (before after : List VarState) (body : List Stmt) : Prop :=
  ∀ fuel refs env m, ScalarFrame m.store before env →
    Executes (execBlock prog fuel refs env body) m (ScopePost before after env)

/-- All-budget statement execution including its declaration, if any. -/
def RunsStmt (prog : Program) (before after : List VarState) (stmt : Stmt) : Prop :=
  ∀ fuel refs env m, ScalarFrame m.store before env →
    Executes (execStmt prog fuel refs env stmt) m (ScopePost before after env)

/-- A running statement followed by a running suffix executes in order. -/
theorem RunsBlock.cons {prog before mid after stmt body} (first : RunsStmt prog before mid stmt)
    (rest : RunsBlock prog mid after body) : RunsBlock prog before after (stmt :: body) := by
  intro fuel refs env m frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    apply (first n refs env m frame).bind
    intro env' state done
    exact (rest n refs env' state done.frame).weaken fun _ _ next => done.then_ next

/-- Running an empty block can finish immediately or exhaust the fuel. -/
theorem RunsBlock.nil (prog : Program) (vars : List VarState) : RunsBlock prog vars vars [] := by
  intro fuel refs env m frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n => exact Executes.pure (ScopePost.same frame rfl)

/-- Running a pass statement can finish immediately or exhaust the budget. -/
theorem RunsStmt.pass (prog : Program) (vars : List VarState) : RunsStmt prog vars vars .pass := by
  intro fuel refs env m frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n => exact (Executes.pure (ScopePost.same frame rfl)).nested 1

/-- Declaring a scalar extends the block's local scope by one fresh binding. -/
theorem RunsStmt.declare {prog vars x t init} (fresh : ∀ u ∈ vars, u.name ≠ x)
    (scalar : t = .int ∨ t = .bool) (typed : ∀ e, init = some e → ScalarTyped vars e t) :
    RunsStmt prog vars (scalarLocal x t init.isSome :: vars) (.decl x t init) := by
  intro fuel refs env m frame
  apply (execScalarDecl (prog := prog) frame fresh scalar typed refs fuel).weaken
  rintro _ store ⟨rfl, next⟩
  exact ScopePost.decl next

/-- Assigning an owned scalar updates its checker binding and its cell,
leaving the names in scope unchanged. -/
theorem RunsStmt.assign {prog vars e} {old new : VarState} (member : old ∈ vars)
    (name : new.name = old.name) (type : new.ty = old.ty) (typed : ScalarTyped vars e old.ty)
    (newCell : ∀ w, ScalarValue old.ty w → ScalarCell new w) :
    RunsStmt prog vars (setVar.go new vars) (.assign (.var old.name) e) := by
  intro fuel refs env m frame
  apply (execScalarAssign (prog := prog) frame member name type typed newCell refs fuel).weaken
  rintro _ store ⟨rfl, after⟩
  exact ScopePost.same after (by simpa using congrArg List.length (setVar_names new vars))

/-- Printing values preserves the entire local scope. -/
theorem RunsStmt.print {prog vars args} (typed : ∀ e ∈ args, ∃ t, ScalarTyped vars e t) :
    RunsStmt prog vars vars (.print args) := by
  intro fuel refs env m frame
  apply (execScalarPrint frame prog args typed refs fuel).weaken
  rintro _ store ⟨rfl, after⟩
  exact ScopePost.same after rfl

end MojoGrimoire.Soundness
