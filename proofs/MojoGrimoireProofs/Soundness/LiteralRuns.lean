import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.ScalarRead

/-!
Evaluating an expression whose value the checker knows, since it is made of
literals (`MojoGrimoire.Check.flowLiteral`), gives that value and changes
nothing. So `and` and `or` skip the right operand that the checker says
they skip (`shortCircuit`).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The value of a literal that the checker knows. -/
def literalOf : FlowLiteral → Value
  | .integer n => .intLit n
  | .boolean b => .bool b

/-- The value of a known literal is a scalar. -/
theorem literalOf_scalar (x : FlowLiteral) : ∃ t, ScalarValue t (literalOf x) ∧ (t = .int ∨ t = .bool) := by
  cases x with
  | integer n => exact ⟨.int, .intLit n, .inl rfl⟩
  | boolean b => exact ⟨.bool, .bool b, .inr rfl⟩

/-- A known literal that has a type has a scalar one. -/
theorem literalOf_type {store : Array Value} {t : Ty} {x : FlowLiteral} (h : OperandAt store t (.val (literalOf x))) :
    t = .int ∨ t = .bool := by
  cases h with
  | val typed =>
    rcases typed with ⟨none, -⟩ | typed
    · cases x <;> cases none
    · generalize literalOf x = v at typed
      cases typed <;> simp

/-- The truth value of a known literal is the one the checker finds. -/
theorem literalOf_truth (x : FlowLiteral) : truthOf (literalOf x) = some x.truth := by
  cases x <;> rfl

/-- A unary operator on a known literal gives the literal that the checker
finds. -/
theorem unary_literal {op : UnOp} {x y : FlowLiteral} (h : FlowLiteral.unary op x = some y) :
    unary op (literalOf x) = pure (literalOf y) := by
  cases op <;> cases x <;> cases h <;> rfl

/-- A binary operator on two known literals gives the literal that the
checker finds, or exceeds the size of a literal. -/
theorem binary_literal {op : BinOp} {x y z : FlowLiteral} (h : FlowLiteral.binary op x y = some z)
    (constant : Unit → Bool) (m : Machine) : ReadOnly (binary op (literalOf x) (literalOf y) constant) m (literalOf z) := by
  have sized : ∀ n : Int, ReadOnly (match some (if n == 0 || n.natAbs.log2 < literalBits then
      IntLiteralResult.value n else .outOfFuel) with
      | some (.value n) => (pure (.intLit n) : EvalM Value)
      | some .outOfFuel => fail .outOfFuel
      | some .negativeShift => throw (.outside "a literal shifted by a negative count")
      | some .needsFloat | none => throw (.outside "a float literal")) m (.intLit n) := by
    intro n
    by_cases small : (n == 0 || decide (n.natAbs.log2 < literalBits)) = true
    · rw [ite_eq_left small]; exact ReadOnly.pure _ m
    · rw [ite_eq_right small]; exact ReadOnly.out _ m
  cases x <;> cases y
  case integer.boolean | boolean.integer => cases h
  case boolean.boolean x y =>
    cases op <;> cases h <;> simp only [literalOf, binary, computes, compares, Value.toInt, Value.order] <;>
      exact ReadOnly.pure _ m
  case integer.integer x y =>
    cases op <;> cases h
    case add => show ReadOnly (literalBinary .add x y) m (.intLit (x + y)); exact sized (x + y)
    case sub => show ReadOnly (literalBinary .sub x y) m (.intLit (x - y)); exact sized (x - y)
    case mul =>
      show ReadOnly (literalBinary .mul x y) m (.intLit (x * y))
      simp only [literalBinary, BinOp.intOp?, Option.map_some, IntOp.evalLiteral]
      by_cases zero : (x == 0 || y == 0) = true
      · rw [ite_eq_left zero]
        have none : x * y = 0 := by
          rcases (Bool.or_eq_true _ _).mp zero with h | h <;> simp [eq_of_beq h]
        rw [none]
        exact ReadOnly.pure _ m
      · rw [ite_eq_right zero]
        by_cases large : x.natAbs.log2 + y.natAbs.log2 ≥ literalBits
        · rw [ite_eq_left large]; exact ReadOnly.out _ m
        · rw [ite_eq_right large]; exact sized (x * y)
    case floorDiv =>
      have same : (if y == 0 then 0 else x.fdiv y) = x.fdiv y := by
        split
        · rename_i zero; rw [eq_of_beq zero, Int.fdiv_zero]
        · rfl
      show ReadOnly (literalBinary .floorDiv x y) m (.intLit (if y == 0 then 0 else x.fdiv y))
      rw [same]
      exact sized (x.fdiv y)
    case mod =>
      show ReadOnly (literalBinary .mod x y) m (.intLit (intRemainder x y)); exact sized (intRemainder x y)
    all_goals exact ReadOnly.pure _ m

/-- An expression that is evaluated whole gives as a result and as an operand
the value that it gives, and changes nothing. -/
theorem wholeRuns {prog : Program} {env : Env} {m : Machine} {e : Expr} {v : Value}
    (value : ∀ fuel, ReadOnly (evalExpr prog fuel env e) m v)
    (direct : ∀ n, evalResult prog (n + 1) env e = nested 1 (do pure (.value (← evalExpr prog n env e))) ∧
      evalOperand prog (n + 1) env e = nested 1 (do pure (Operand.ofResult (← evalResult prog n env e)))) (fuel : Nat) :
    ReadOnly (evalExpr prog fuel env e) m v ∧ ReadOnly (evalResult prog fuel env e) m (.value v) ∧
      ReadOnly (evalOperand prog fuel env e) m (.val v) := by
  have result : ∀ fuel, ReadOnly (evalResult prog fuel env e) m (.value v) := by
    intro fuel
    cases fuel with
    | zero => exact ReadOnly.out _ m
    | succ n =>
      rw [(direct n).1]
      exact ((value n).bind (f := fun v => Pure.pure (Result.value v)) (ReadOnly.pure _ m)).nested 1
  refine ⟨value fuel, result fuel, ?_⟩
  cases fuel with
  | zero => exact ReadOnly.out _ m
  | succ n =>
    rw [(direct n).2]
    exact ((result n).bind (f := fun r => Pure.pure (Operand.ofResult r)) (ReadOnly.pure _ m)).nested 1

/-- An expression whose value the checker knows gives that value, as a value,
as a result and as an operand, and changes nothing. -/
theorem literalRuns {prog : Program} {env : Env} (m : Machine) : (e : Expr) → (x : FlowLiteral) →
    flowLiteral e = some x → (fuel : Nat) → ReadOnly (evalExpr prog fuel env e) m (literalOf x) ∧
      ReadOnly (evalResult prog fuel env e) m (.value (literalOf x)) ∧
      ReadOnly (evalOperand prog fuel env e) m (.val (literalOf x))
  | .int n , x, known => by
    cases known
    exact wholeRuns (fun fuel depth _ => readInt prog fuel env n _) fun _ => ⟨rfl, rfl⟩
  | .bool b , x, known => by
    cases known
    exact wholeRuns (fun fuel depth _ => readBool prog fuel env b _) fun _ => ⟨rfl, rfl⟩
  | .unary op a , x, known => by
    obtain ⟨y, inner, found⟩ := Option.bind_eq_some_iff.mp known
    have arg := literalRuns (prog := prog) (env := env) m a y inner
    obtain ⟨t, typed, -⟩ := literalOf_scalar y
    refine wholeRuns (fun fuel => ?_) fun _ => ⟨rfl, rfl⟩
    cases fuel with
    | zero => exact ReadOnly.out _ m
    | succ n =>
      have direct : ReadOnly (do unary op (← evalExpr prog n env a)) m (literalOf x) := by
        refine (arg n).1.bind ?_
        rw [unary_literal found]
        exact ReadOnly.pure _ m
      have tested : ReadOnly (do testedResult op (← evalResult prog n env a) (destroy prog n)) m (literalOf x) := by
        refine (arg n).2.1.bind ?_
        simp only [testedResult, unary_literal found, pure_bind]
        exact (destroyScalar typed prog n m).bind (ReadOnly.pure _ m)
      have notPlace : ∀ p, a ≠ .place p := by rintro p rfl; cases inner
      cases op with
      | invert => cases y <;> cases found
      | _ => cases a <;> first | exact absurd rfl (notPlace _) | exact direct.nested 1 | exact tested.nested 1
  | .binary op a b , x, known => by
    obtain ⟨y, first, rest⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨z, second, found⟩ := Option.bind_eq_some_iff.mp rest
    have left := literalRuns (prog := prog) (env := env) m a y first
    have right := literalRuns (prog := prog) (env := env) m b z second
    have arith : op ≠ .and ∧ op ≠ .or := by
      constructor <;> rintro rfl <;> cases y <;> cases z <;> cases found
    refine wholeRuns (fun fuel => ?_) fun _ => ⟨rfl, rfl⟩
    cases fuel with
    | zero => exact ReadOnly.out _ m
    | succ n =>
      obtain ⟨lit, same⟩ := evalExpr_binary arith prog n env a b
      obtain ⟨t, ty, st⟩ := literalOf_scalar y
      obtain ⟨u, tz, su⟩ := literalOf_scalar z
      rw [same]
      refine ReadOnly.nested 1 ((left n).2.2.bind ((right n).2.2.bind ?_))
      exact (loadPair_loads ⟨t, .val ty.valueOf, st⟩ ⟨u, .val tz.valueOf, su⟩ prog n env _ lit).bind
        (binary_literal found _ m)
  | .num .., _, known | .str .., _, known | .place .., _, known | .transfer .., _, known
  | .copy .., _, known | .call .., _, known | .method .., _, known | .callValue .., _, known
  | .list .., _, known | .listInit .., _, known | .withDrops .., _, known | .temp .., _, known
  | .funRef .., _, known => by cases known

end MojoGrimoire.Soundness
