import MojoGrimoire.Check.Reach
import MojoGrimoire.Soundness.ScalarOperand
import MojoGrimoire.Soundness.Execution

/-!
A literal test can exhaust its resources like any expression. Whenever
it finishes, it gives exactly the value used to restrict flow. The proof
follows operand evaluation, including the loads before a comparison and
the destruction of a temporary tested by `not`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace Literal

/-- Literal arithmetic has not yet been narrowed to machine width. -/
def value : FlowLiteral → Value
  | .integer n => .intLit n
  | .boolean b => .bool b

variable {prog : Program} {env : Env} {m : Machine} {e : Expr} {x y z : FlowLiteral}

/-- A known literal has no place to look up, call to make or result to borrow. -/
theorem direct (h : flowLiteral e = some x) (n : Nat) :
    evalResult prog (n+1) env e = nested 1 (do pure (.value (← evalExpr prog n env e))) ∧
    evalOperand prog (n+1) env e = nested 1 (do pure (Operand.ofResult (← evalResult prog n env e))) := by
  cases e <;> first | exact ⟨rfl, rfl⟩ | simp [flowLiteral] at h

/-- Read-only evaluation at each fuel gives a value result. -/
theorem result (h : flowLiteral e = some x)
    (run : ∀ n, ReadOnly (evalExpr prog n env e) m (value x)) (n : Nat) :
    ReadOnly (evalResult prog n env e) m (.value (value x)) := by
  cases n with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    rw [(direct h n).1]
    apply ReadOnly.nested
    apply (run n).bind
    exact ReadOnly.pure _ _

/-- A literal used as an operand has the same value at the later load. -/
theorem operand (h : flowLiteral e = some x)
    (run : ∀ n, ReadOnly (evalExpr prog n env e) m (value x)) (n : Nat) :
    ReadOnly (evalOperand prog n env e) m (.val (value x)) := by
  cases n with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    rw [(direct h n).2]
    apply ReadOnly.nested
    apply (result h run n).bind
    exact ReadOnly.pure _ _

theorem load (n : Nat) :
    ReadOnly (loadOperand prog n env (.val (value x))) m (value x) := by
  cases n
  · exact ReadOnly.out _ _
  · exact (ReadOnly.pure _ _).nested 1

theorem negation {a : Expr} {op : UnOp} (h : flowLiteral a = some x)
    (opOk : FlowLiteral.unary op x = some z)
    (run : ∀ n, ReadOnly (evalExpr prog n env a) m (value x)) (n : Nat) :
    ReadOnly (evalExpr prog (n+1) env (.unary op a)) m (value z) := by
  have act : unary op (value x) = pure (value z) := by
    cases op <;> cases x <;> simp [FlowLiteral.unary] at opOk <;> subst z <;> rfl
  have directRun : ReadOnly (do unary op (← evalExpr prog n env a)) m (value z) :=
    (run n).bind (by rw [act]; exact ReadOnly.pure _ _)
  have tested : ReadOnly (do testedResult op (← evalResult prog n env a) (destroy prog n)) m (value z) := by
    apply (result h run n).bind
    simp only [testedResult, act, pure_bind]
    cases x with
    | integer k => exact (destroyScalar (.intLit k) prog n m).bind (ReadOnly.pure _ _)
    | boolean b => exact (destroyScalar (.bool b) prog n m).bind (ReadOnly.pure _ _)
  cases op <;> cases a <;> first | exact directRun.nested 1 | exact tested.nested 1 | cases opOk

theorem operation {a b : Expr} {op : BinOp} (ha : flowLiteral a = some x)
    (hb : flowLiteral b = some y) (opOk : FlowLiteral.binary op x y = some z)
    (left : ∀ n, ReadOnly (evalExpr prog n env a) m (value x))
    (right : ∀ n, ReadOnly (evalExpr prog n env b) m (value y)) (n : Nat) :
    ReadOnly (evalExpr prog (n+1) env (.binary op a b)) m (value z) := by
  have act : binary op (value x) (value y) = pure (value z) := by
    cases op <;> cases x <;> cases y <;>
      simp only [FlowLiteral.binary, FlowLiteral.ordered, BinOp.arith, Option.some.injEq, reduceCtorEq] at opOk <;> subst z <;> rfl
  have step : ReadOnly (do
      let os := [← evalOperand prog n env a, ← evalOperand prog n env b]
      let [u, v] ← loadFirst Operand.rank (loadOperand prog n env) os | stuck "two operands"
      binary op u v) m (value z) := by
    apply (operand ha left n).bind
    apply (operand hb right n).bind
    simp only [loadFirst, List.all_cons, Operand.rank, List.all_nil, BEq.rfl, Bool.and_self,
      ite_true, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
    apply (load n).bind
    apply (load n).bind
    simp only [act]
    exact ReadOnly.pure _ _
  cases op <;> first | exact step.nested 1 | cases x <;> cases y <;> cases opOk

/-- At every amount of fuel and available depth, the literal is read
without effects or evaluation stops for lack of resources. -/
theorem literalRead {e : Expr} {x : FlowLiteral} (h : flowLiteral e = some x) (n : Nat) :
    ReadOnly (evalExpr prog n env e) m (value x) := by
  cases n with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    cases e with
    | int k => simp [flowLiteral] at h; subst x; exact (ReadOnly.pure _ _).nested 1
    | bool b => simp [flowLiteral] at h; subst x; exact (ReadOnly.pure _ _).nested 1
    | unary op a =>
      simp only [flowLiteral, Option.bind_eq_some_iff] at h
      obtain ⟨y, arg, step⟩ := h
      exact negation arg step (fun k => literalRead arg k) n
    | binary op a b =>
      simp only [flowLiteral, Option.bind_eq_some_iff] at h
      obtain ⟨u, left, v, right, step⟩ := h
      exact operation left right step (fun k => literalRead left k) (fun k => literalRead right k) n
    | _ => simp [flowLiteral] at h
termination_by structural e

end Literal

/-- A read-only act can strengthen an existing postcondition with its
precise result. Both facts refer to the same depth and fuel. -/
theorem Executes.withValue {α : Type} {x : EvalM α} {m : Machine} {a : α} {post ret}
    (run : Executes x m post ret) (read : ReadOnly x m a) :
    Executes x m (fun v store => post v store ∧ v = a) ret := by
  intro d
  have r := run d
  rcases read d with ok | err
  · rw [ok] at r ⊢
    exact ⟨r.1, r.2, rfl⟩
  · generalize x.run {m with depth := d} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    trivial

/-- A completed condition takes a possible edge. -/
theorem Executes.condition {prog : Program} {env : Env} {m : Machine} {c : Expr} {fuel : Nat} {post ret}
    (run : Executes (evalExpr prog fuel env c) m post ret) :
    Executes (evalExpr prog fuel env c) m
      (fun v store => post v store ∧ ∀ b, v = .bool b → canTake c b = true) ret := by
  cases h : flowLiteral c with
  | none => exact run.weaken fun _ _ p => ⟨p, by simp [canTake, h]⟩
  | some x =>
    apply (run.withValue (Literal.literalRead h fuel)).weaken
    rintro _ _ ⟨p, rfl⟩
    exact ⟨p, by cases x <;> simp [Literal.value, canTake, h]⟩

end MojoGrimoire.Soundness
