import MojoGrimoireProofs.Soundness.LiteralRuns
import MojoGrimoireProofs.Soundness.ScalarTyping

/-!
Evaluating a condition whose outcome the checker knows while it draws the flow
graph (`MojoGrimoire.Check.canTake`) gives that outcome. The checker knows that of a
literal (`flowLiteral`), and of an expression of one integer type or of Booleans
that it computes (`scalarLiteral`), as `True ^ False`. The programs that the proofs
cover write no number of another type than `Int`, so only Booleans are left here.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The expression `e` gives the Boolean `b`, as a value, as a result and as an
operand, and changes nothing. -/
def GivesBool (prog : Program) (e : Expr) (b : Bool) : Prop :=
  ∀ (env : Env) (m : Machine) (fuel : Nat), ReadOnly (evalExpr prog fuel env e) m (.bool b) ∧
    ReadOnly (evalResult prog fuel env e) m (.value (.bool b)) ∧
    ReadOnly (evalOperand prog fuel env e) m (.val (.bool b))

theorem Number.truth_bool (b : Bool) : (Number.bool b).truth = b := by cases b <;> decide +kernel

/-- What `not` and a truth test make of a Boolean. -/
theorem GivesBool.tested {prog : Program} {a : Expr} {b : Bool} (h : GivesBool prog a b) (notPlace : ∀ p, a ≠ .place p)
    {op : UnOp} {r : Bool} (is : op = .not ∧ r = !b ∨ op = .truth ∧ r = b) : GivesBool prog (.unary op a) r := by
  intro env m fuel
  refine wholeRuns (fun fuel => ?_) (fun _ => ⟨rfl, rfl⟩) fuel
  cases fuel with
  | zero => exact ReadOnly.out _ m
  | succ n =>
    have same : unary op (.bool b) = pure (.bool r) := by rcases is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have tested : ReadOnly (do testedResult op (← evalResult prog n env a) (destroy prog n)) m (.bool r) := by
      refine (h env m n).2.1.bind ?_
      simp only [testedResult, same, pure_bind]
      exact (destroyScalar (.bool b) prog n m).bind (ReadOnly.pure _ m)
    rcases is with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases a <;>
      first | exact absurd rfl (notPlace _) | exact tested.nested 1

/-- What `&`, `|` and `^` make of two Booleans. -/
theorem GivesBool.combined {prog : Program} {a b : Expr} {x y r : Bool} (ha : GivesBool prog a x) (hb : GivesBool prog b y)
    {op : BinOp} (arith : op ≠ .and ∧ op ≠ .or) (same : ∀ constant, binary op (.bool x) (.bool y) constant = pure (.bool r)) :
    GivesBool prog (.binary op a b) r := by
  intro env m fuel
  refine wholeRuns (fun fuel => ?_) (fun _ => ⟨rfl, rfl⟩) fuel
  cases fuel with
  | zero => exact ReadOnly.out _ m
  | succ n =>
    obtain ⟨lit, eq⟩ := evalExpr_binary arith prog n env a b
    rw [eq]
    refine ReadOnly.nested 1 ((ha env m n).2.2.bind ((hb env m n).2.2.bind ?_))
    refine (loadPair_loads ⟨.bool, .val (ScalarValue.bool x).valueOf, .inr rfl⟩
      ⟨.bool, .val (ScalarValue.bool y).valueOf, .inr rfl⟩ prog n env _ lit).bind ?_
    simp only [operandValue, same]
    exact ReadOnly.pure _ m

set_option smartUnfolding false in
/-- What the checker computes of an operation, it computes from its left operand. -/
theorem scalarLiteral_left {op : BinOp} {a b : Expr} {x : Number} (h : scalarLiteral (.binary op a b) = some x) :
    ∃ y, scalarLiteral a = some y := by
  change Option.bind (scalarLiteral a) _ = some x at h
  obtain ⟨y, left, -⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨y, left⟩

set_option smartUnfolding false in
/-- Of a Boolean on the left, the checker computes `&`, `|` and `^` with a Boolean on the right. -/
theorem scalarLiteral_right {op : BinOp} {a b : Expr} {p : Bool} {x : Number} (left : scalarLiteral a = some (.bool p))
    (h : scalarLiteral (.binary op a b) = some x) : ∃ q, scalarLiteral b = some (.bool q) ∧
      (op = .bitAnd ∧ x = .bool (p && q) ∨ op = .bitOr ∧ x = .bool (p || q) ∨ op = .bitXor ∧ x = .bool (p != q)) := by
  change Option.bind (scalarLiteral a) _ = some x at h
  rw [left] at h
  have h : Option.bind (scalarLiteral b) (fun z => match op, z with
      | .bitAnd, .bool q => some (.bool (p && q))
      | .bitOr, .bool q => some (.bool (p || q))
      | .bitXor, .bool q => some (.bool (p != q))
      | _, _ => none) = some x := by cases b <;> exact h
  obtain ⟨z, right, h⟩ := Option.bind_eq_some_iff.mp h
  cases z with
  | bool q => refine ⟨q, right, ?_⟩; cases op <;> cases h <;> simp
  | _ => cases op <;> cases h

/-- What the checker computes of a typed expression is a Boolean, and evaluation gives the same one. -/
theorem scalarLiteral_runs {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars e t) :
    ∀ x, scalarLiteral e = some x → t = .bool ∧ ∃ b, x = .bool b ∧ GivesBool prog e b := by
  induction typed with
  | bool b =>
    intro x known
    cases known
    exact ⟨rfl, b, rfl, fun env m => literalRuns m (.bool b) (.boolean b) rfl⟩
  | @unary op a ta t arg _ _ checked ih =>
    intro x known
    change Option.bind (scalarLiteral a) _ = some x at known
    obtain ⟨y, inner, known⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨rfl, b, rfl, runs⟩ := ih y inner
    have notPlace : ∀ p, a ≠ .place p := by rintro p rfl; cases inner
    cases op <;> cases known <;> cases checked
    · exact ⟨rfl, _, rfl, runs.tested notPlace (.inl ⟨rfl, by simp only [Number.truth_bool]⟩)⟩
    · exact ⟨rfl, _, rfl, runs.tested notPlace (.inr ⟨rfl, by simp only [Number.truth_bool]⟩)⟩
  | @binary op a b ta tb t _ _ _ _ _ checked iha ihb =>
    intro x known
    obtain ⟨y, left⟩ := scalarLiteral_left known
    obtain ⟨rfl, p, rfl, runs⟩ := iha y left
    obtain ⟨q, right, computed⟩ := scalarLiteral_right left known
    obtain ⟨rfl, _, ⟨⟩, more⟩ := ihb _ right
    rcases computed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases checked <;>
      exact ⟨rfl, _, rfl, runs.combined more (by simp) fun _ => rfl⟩
  | @short op a b t _ _ decided _ iha =>
    intro x known
    obtain ⟨y, left⟩ := scalarLiteral_left known
    obtain ⟨rfl, p, rfl, runs⟩ := iha y left
    have logic : op = .or ∨ op = .and := by
      unfold shortCircuit at decided
      split at decided
      · split at decided
        · exact .inl (eq_of_beq decided)
        · exact .inr (eq_of_beq decided)
      · cases decided
    obtain ⟨z, -, computed⟩ := scalarLiteral_right left known
    rcases computed with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases logic with h | h <;> cases h
  | _ => intro x known; cases known

/-- A typed condition can take either edge, or it gives the Boolean of the only edge that it can take. -/
theorem decidedTest {prog : Program} {strict : Prop} {vars : List VarState} {c : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars c t) :
    (∀ b, canTake c b = true) ∨ ∃ b, canTake c b = true ∧ GivesBool prog c b := by
  have computed (rest : ∀ b, canTake c b = (scalarLiteral c).all (·.truth == b)) :
      (∀ b, canTake c b = true) ∨ ∃ b, canTake c b = true ∧ GivesBool prog c b := by
    cases known : scalarLiteral c with
    | none => exact .inl fun b => by rw [rest, known]; rfl
    | some x =>
      obtain ⟨-, b, rfl, runs⟩ := scalarLiteral_runs typed x known
      exact .inr ⟨b, by rw [rest, known]; simp only [Option.all_some, Number.truth_bool, beq_self_eq_true], runs⟩
  cases known : flowLiteral c with
  | none => exact computed fun b => by simp only [canTake, known]; cases scalarLiteral c <;> rfl
  | some x =>
    cases x with
    | integer n => exact computed fun b => by simp only [canTake, known]; cases scalarLiteral c <;> rfl
    | boolean b => exact .inr ⟨b, by simp [canTake, known], fun env m => literalRuns m c _ known⟩

end MojoGrimoire.Soundness
