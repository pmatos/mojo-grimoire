import MojoGrimoireProofs.Soundness.ScalarScope

/-!
Scalar branch and loop execution follows the Boolean value of the
condition, which may call a function and so overwrite the store. Each iteration starts with the loop head's invariant, runs
in its own local scope, and uses the remaining fuel for the next test;
no `break` or `continue` leaves it, so it always goes on to that test
(`Executes.iterate`).
Neither changes a cell that the outer variables do not name, and a
`return` inside either leaves it early.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- A nested block returns to the incoming environment, with any changes
it made to the outer cells, when every function is safe to call with less
fuel. It finishes only if `live` holds, and returns a value of the type
`res`. -/
def RunsScope (prog : Program) (res : Ty) (before after : List VarState) (live : Bool)
    (body : List Stmt) : Prop :=
  ∀ fuel env m, SafeCalls prog fuel → ScalarFrame prog m.store before env →
    Executes (execBlock prog fuel false env body) m
      (fun _ store => live = true ∧ ScalarFrame prog store after env ∧ Confined env env m.store store)
      (ReturnPost prog res env m.store)

/-- Forget nested locals and any path information lost at the join. -/
theorem RunsBlock.scoped {prog res before after joined live body}
    (run : RunsBlock prog res before after live body)
    (join : ScalarWeaker (after.drop (after.length - before.length)) joined) :
    RunsScope prog res before joined live body := by
  intro fuel env m calls frame
  exact (run fuel env m calls frame).weaken fun _ _ done =>
    ⟨done.1, (done.2.exit frame).weaken join, done.2.confined.scope⟩

/-- A block that never finishes satisfies every description of its exit. -/
theorem RunsScope.dead {prog res before after body} (run : RunsScope prog res before after false body)
    (other : List VarState) (live : Bool) : RunsScope prog res before other live body := by
  intro fuel env m calls frame
  exact (run fuel env m calls frame).weaken fun _ _ done => nomatch done.1

/-- A value of the type `Bool` is a Boolean. -/
theorem ValueOf.bool {v : Value} (typed : ValueOf .bool v) : ∃ b, v = .bool b := by
  rcases typed with ⟨-, h⟩ | typed
  · cases h
  · cases typed with | bool b => exact ⟨b, rfl⟩

/-- A scalar condition evaluates to a Boolean, which is the one it states
when it is a literal, and overwrites the store for the variables, when
every function is safe to call with less fuel. -/
theorem scalarCondition {prog vars env m c fuel} {ret : Result → Array Value → Prop}
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel)
    (condition : ScalarTyped prog vars c .bool) :
    Executes (evalExpr prog fuel env c) m
      (fun v store => (∃ b, v = .bool b ∧ canTake c b = true) ∧ Overwrites env m.store store) ret := by
  have unknown (free : ∀ b, canTake c b = true) : Executes (evalExpr prog fuel env c) m
      (fun v store => (∃ b, v = .bool b ∧ canTake c b = true) ∧ Overwrites env m.store store) ret :=
    (frame.eval calls condition (.inr (.inl rfl))).value.mono
      (fun _ _ ⟨typed, grown⟩ => ⟨typed.bool.imp fun b eq => ⟨eq, free b⟩, grown⟩) (fun _ _ h => h.elim)
  cases known : flowLiteral c with
  | none => exact unknown fun b => by simp [canTake, known]
  | some x =>
    cases x with
    | integer n => exact unknown fun b => by simp [canTake, known]
    | boolean t =>
      apply (literalRuns m c _ known fuel).1.executes.mono _ (fun _ _ h => h)
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨⟨t, rfl, by simp [canTake, known]⟩, .refl _ _⟩

/-- Running a branch's block from the store a condition leaves keeps the
frame it started with, and the cells it was confined to. -/
theorem RunsScope.after {prog res before after live body} (run : RunsScope prog res before after live body)
    {fuel env} {m s : Machine} (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store before env)
    (grown : Overwrites env m.store s.store) :
    Executes (execBlock prog fuel false env body) s
      (fun _ store => live = true ∧ ScalarFrame prog store after env ∧ Confined env env m.store store)
      (ReturnPost prog res env m.store) :=
  (run fuel env s calls (frame.overwrite grown)).mono
    (fun _ _ done => ⟨done.1, done.2.1, (Confined.ofOverwrites grown).trans done.2.2⟩)
    (fun _ _ ret => ⟨ret.1, (Confined.ofOverwrites grown).trans ret.2.1, ret.2.2⟩)

/-- The condition of an `if` that the program writes is no head of a guarded
block, so the statement runs one of its two branches. -/
theorem runBranches_plain {prog : Program} {vars : List VarState} {c : Expr}
    (typed : ScalarTyped prog vars c .bool) (env : Env) (test : Expr → EvalM Value) (run : Env → List Stmt → EvalM Env)
    (a b : List Stmt) :
    runBranches env test run c a b = (do
      let blk := if ← asBool (← test c) then a else b
      discard (nested 1 (run env blk))
      pure env) := by
  apply runBranches_test
  rintro g inner rfl
  generalize result : Ty.bool = t at typed
  cases typed with
  | call callee => rw [callee.ordinary.block] at inner; cases inner
  | print => cases result
  | construct => cases result
  | initializer => cases result

/-- Either branch leaves the same outer checker frame after the join. The
branch statement finishes only if one of its branches may. -/
theorem RunsStmt.branch {prog res before after c yes no liveYes liveNo}
    (condition : ScalarTyped prog before c .bool)
    (thenRuns : canTake c true = true → RunsScope prog res before after liveYes yes)
    (elseRuns : canTake c false = true → RunsScope prog res before after liveNo no)
    (names : (liveYes || liveNo) = true → after.map VarState.name = before.map VarState.name) :
    RunsStmt prog res before after (liveYes || liveNo) (.ifElse c yes no) := by
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have calls := calls.mono (Nat.le_succ n)
    rw [execStmt, show (Stmt.ifElse c yes no).unmade? = none from rfl]
    apply Executes.nested 1
    dsimp only
    rw [runBranches_plain condition]
    apply (scalarCondition frame calls condition).bind
    rintro _ s ⟨⟨b, rfl, taken⟩, grown⟩
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · apply (((elseRuns taken).after calls frame grown).nested 1).discard.bind
      rintro _ state ⟨_, done⟩
      have live : (liveYes || liveNo) = true := by simp [done.1]
      exact Executes.pure ⟨live, ScopePost.same done.2.1 (names live) done.2.2⟩
    · apply (((thenRuns taken).after calls frame grown).nested 1).discard.bind
      rintro _ state ⟨_, done⟩
      have live : (liveYes || liveNo) = true := by simp [done.1]
      exact Executes.pure ⟨live, ScopePost.same done.2.1 (names live) done.2.2⟩

/-- The interpreter's loop worker can run any number of iterations. The
backedge reestablishes the head frame used for the next condition. -/
theorem execScalarWhile {prog res head c body live} (condition : ScalarTyped prog head c .bool)
    (bodyRuns : canTake c true = true → RunsScope prog res head head live body) (fuel : Nat) (env : Env)
    (m : Machine) (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store head env) :
    Executes (execWhile prog fuel false env c body) m (fun env' store =>
      env' = env ∧ canTake c false = true ∧ ScalarFrame prog store head env' ∧ Confined env env m.store store)
      (ReturnPost prog res env m.store) := by
  induction fuel generalizing m with
  | zero => exact Executes.out m _
  | succ n ih =>
    have calls := calls.mono (Nat.le_succ n)
    rw [execWhile]
    rw [loopTest_eq]
    apply (scalarCondition frame calls condition).bind
    rintro _ s ⟨⟨b, rfl, taken⟩, grown⟩
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · exact Executes.pure ⟨rfl, taken, frame.overwrite grown, Confined.ofOverwrites grown⟩
    · apply ((bodyRuns taken).after calls frame grown).iterate.bind
      rintro _ state ⟨rfl, _, done⟩
      simp only [ite_true]
      apply (ih state calls done.2.1).mono
      · rintro _ store ⟨rfl, ends, last, confined⟩
        exact ⟨rfl, ends, last, done.2.2.trans confined⟩
      · exact fun _ _ ret => ⟨ret.1, done.2.2.trans ret.2.1, ret.2.2⟩

/-- A loop's initial entry and every later iteration satisfy its head
invariant. Its outer scope after termination satisfies the exit state. -/
theorem RunsStmt.loop {prog res before head after c body live} (entry : ScalarWeaker before head)
    (condition : ScalarTyped prog head c .bool) (bodyRuns : canTake c true = true → RunsScope prog res head head live body)
    (exit : ScalarWeaker head after) :
    RunsStmt prog res before after (canTake c false) (.whileLoop c body) := by
  have names : after.map VarState.name = before.map VarState.name := exit.names.trans entry.names
  intro fuel env m calls pre
  have frame := pre.weaken entry
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have calls := calls.mono (Nat.le_succ n)
    apply Executes.nested 1
    apply Executes.nested 1
    rw [loopTest_eq]
    apply (scalarCondition frame calls condition).bind
    rintro _ s ⟨⟨b, rfl, taken⟩, grown⟩
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · exact Executes.pure ⟨taken, ScopePost.same ((frame.overwrite grown).weaken exit) names
        (Confined.ofOverwrites grown)⟩
    · apply ((bodyRuns taken).after calls frame grown).iterate.bind
      rintro _ state ⟨rfl, _, done⟩
      simp only [ite_true]
      apply (execScalarWhile condition bodyRuns n env state calls done.2.1).mono
      · rintro _ store ⟨rfl, ends, last, confined⟩
        exact ⟨ends, ScopePost.same (last.weaken exit) names (done.2.2.trans confined)⟩
      · exact fun _ _ ret => ⟨ret.1, done.2.2.trans ret.2.1, ret.2.2⟩

end MojoGrimoire.Soundness
