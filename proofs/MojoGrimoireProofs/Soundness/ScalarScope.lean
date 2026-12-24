import MojoGrimoireProofs.Soundness.ScalarPrint
import MojoGrimoireProofs.Soundness.ScalarWeaker

/-!
Scalar blocks grow their local environment at the front. Leaving a branch
or loop body discards exactly those new bindings. Outer cells still
reflect assignments performed inside the nested scope. A block changes no
cell that its starting variables do not name, and adds its locals in new
cells or, references bound with `ref`, in cells of its starting
variables, under the assumption that every function is safe to call with less
fuel. A `return` leaves the block early with a value of the body's result
type, after code that changed only the cells of its variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- After a block the original environment is a suffix. The number of
extra bindings matches the new variables in the checker, which come
first, and the variables after them name those of `before`. The block
changed no cell of the starting store `old` outside its own variables. -/
structure ScopePostAt (parts : Bool) (fields : List Ref) (prog : Program) (before after : List VarState)
    (env : Env) (old : Array Value) (result : Env) (store : Array Value) : Prop where
  frame : ScalarFrameAt parts prog store after result
  locals : ∃ new : Env, result = new ++ env ∧ after.length = new.length + before.length
  outer : (after.drop (after.length - before.length)).map VarState.name = before.map VarState.name
  confined : ConfinedTo fields env result old store

/-- The existing scalar grammar changes no path in a struct cell. -/
abbrev ScopePost := ScopePostAt false []

/-- No new binding was introduced by this operation. -/
theorem ScopePost.same {parts fields} {before after : List VarState} {env old store}
    (frame : ScalarFrameAt parts prog store after env) (names : after.map VarState.name = before.map VarState.name)
    (confined : ConfinedTo fields env env old store) : ScopePostAt parts fields prog before after env old env store := by
  have length : after.length = before.length := by simpa using congrArg List.length names
  exact ⟨frame, ⟨[], rfl, by simpa using length⟩, by simpa [length] using names, confined⟩

/-- A new declaration pushes precisely one local binding. -/
theorem ScopePost.decl {vars : List VarState} {v env b old store}
    (frame : ScalarFrame prog store (v :: vars) (b :: env)) (confined : Confined env (b :: env) old store) :
    ScopePost prog vars (v :: vars) env old (b :: env) store :=
  ⟨frame, ⟨[b], rfl, by simp [Nat.add_comm]⟩, by simp, confined⟩

/-- Two successive parts of a block extend the same environment in order. -/
theorem ScopePost.then_ {parts fields} {before mid after env middle final s t u}
    (left : ScopePostAt parts fields prog before mid env s middle t) (right : ScopePostAt parts fields prog mid after middle t final u) :
    ScopePostAt parts fields prog before after env s final u := by
  obtain ⟨xs, one, lenOne⟩ := left.locals
  obtain ⟨ys, two, lenTwo⟩ := right.locals
  refine ⟨right.frame, ⟨ys ++ xs, by simp [two, one], by simp [lenTwo, lenOne, Nat.add_assoc]⟩,
    ?_, left.confined.trans right.confined⟩
  have split : after.length - before.length =
      (after.length - mid.length) + (mid.length - before.length) := by omega
  rw [split, ← List.drop_drop, List.map_drop, right.outer, ← List.map_drop, left.outer]

/-- Removing the block's local variables retains the updated cells of the
outer variables, given the frame the block started from. -/
theorem ScopePost.exit {before after env old result store} {start : Array Value}
    (done : ScopePost prog before after env old result store) (frame : ScalarFrame prog start before env) :
    ScalarFrame prog store (after.drop (after.length - before.length)) env := by
  obtain ⟨new, eq, length⟩ := done.locals
  exact (eq ▸ done.frame).exit _ done.outer frame.names

/-- What a `return` from code that starts from the variables `env` and the
store `old` leaves: a value of the body's result type `res`, no change
to a cell of `old` that `env` does not name, and a whole value of its type
in the cell of each variable of `env` that the function does not own and
that is no reference bound with `ref`. -/
def ReturnPostAt (fields : List Ref) (prog : Program) (res : Ty) (env : Env) (old : Array Value) (r : Result)
    (store : Array Value) : Prop :=
  Returns res r ∧ ConfinedTo fields env env old store ∧ Borrowed prog env store

/-- The scalar grammar's return leaves all struct cells intact. -/
abbrev ReturnPost := ReturnPostAt []

/-- All-budget block execution including the shape of the environment at
exit, when every function is safe to call with less fuel. The block
finishes only if `live` holds, and returns a value of the type `res`. -/
def RunsBlock (prog : Program) (res : Ty) (before after : List VarState) (live : Bool)
    (body : List Stmt) : Prop :=
  ∀ fuel env m, SafeCalls prog fuel → ScalarFrame prog m.store before env →
    Executes (execBlock prog fuel false env body) m
      (fun result store => live = true ∧ ScopePost prog before after env m.store result store)
      (ReturnPost prog res env m.store)

/-- All-budget statement execution including its declaration, if any,
when every function is safe to call with less fuel. The statement
finishes only if `live` holds, and returns a value of the type `res`. -/
def RunsStmt (prog : Program) (res : Ty) (before after : List VarState) (live : Bool)
    (stmt : Stmt) : Prop :=
  ∀ fuel env m, SafeCalls prog fuel → ScalarFrame prog m.store before env →
    Executes (execStmt prog fuel false env stmt) m
      (fun result store => live = true ∧ ScopePost prog before after env m.store result store)
      (ReturnPost prog res env m.store)

/-- A `return` after code that changed only the cells of its variables is
a `return` from the start of that code. -/
theorem ReturnPost.after {parts fields} {prog : Program} {before after : List VarState} {res env mid old new r store}
    (done : ScopePostAt parts fields prog before after env old mid new) (ret : ReturnPostAt fields prog res mid new r store) :
    ReturnPostAt fields prog res env old r store := by
  obtain ⟨new, eq, -⟩ := done.locals
  exact ⟨ret.1, (done.confined.trans ret.2.1).scope, (eq ▸ ret.2.2).suffix⟩

/-- Running an empty block can finish immediately or exhaust the fuel. -/
theorem execBlock_nil {parts fields prog res vars env} {m : Machine} (fuel : Nat)
    (frame : ScalarFrameAt parts prog m.store vars env) :
    Executes (execBlock prog fuel false env []) m
      (fun result store => (true : Bool) = true ∧ ScopePostAt parts fields prog vars vars env m.store result store)
      (ReturnPostAt fields prog res env m.store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n => exact Executes.pure ⟨rfl, ScopePost.same frame rfl
      (Confined.ofOverwrites (OverwritesAt.refl _ _))⟩

/-- An empty block preserves the frame. -/
theorem RunsBlock.nil (prog : Program) (res : Ty) (vars : List VarState) :
    RunsBlock prog res vars vars true [] := by
  intro fuel env m _ frame
  exact execBlock_nil fuel frame

/-- A statement that finishes in its frame and never returns. -/
theorem RunsStmt.ofExec {prog res before after stmt}
    (exec : ∀ fuel env m, SafeCalls prog fuel → ScalarFrame prog m.store before env →
      Executes (execStmt prog fuel false env stmt) m (ScopePost prog before after env m.store)) :
    RunsStmt prog res before after true stmt := fun fuel env m calls frame =>
  (exec fuel env m calls frame).noReturn.weaken fun _ _ done => ⟨rfl, done⟩

/-- Running a pass statement can finish immediately or exhaust the budget. -/
theorem RunsStmt.pass (prog : Program) (res : Ty) (vars : List VarState) :
    RunsStmt prog res vars vars true .pass := by
  apply RunsStmt.ofExec
  intro fuel env m _ frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n => exact (Executes.pure (ScopePost.same frame rfl (Confined.refl env m.store))).nested 1

end MojoGrimoire.Soundness
