import MojoGrimoire.Soundness.ScalarLogic

/-!
Preservation for scalar expression evaluation at every fuel and available
stack depth, including delayed operand loads and short-circuiting.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace ScalarEval

theorem testedScalar {prog : Program} {fuel : Nat} {m : Machine} {op ta t v}
    (arg : ScalarValue ta v) (checked : unaryTy op ta = .ok t) :
    Gives (testedResult op (.value v) (destroy prog fuel)) m (ScalarValue t) := by
  obtain ⟨w, hw, run⟩ := scalarUnary arg checked
  simp only [testedResult, run, pure_bind]
  exact ⟨w, hw, (destroyScalar arg prog fuel m).bind (ReadOnly.pure w m)⟩

theorem unaryStep {prog : Program} {env : Env} {m : Machine} {op a ta t}
    (arg : ScalarEvaluation prog env m a ta) (checked : unaryTy op ta = .ok t) (fuel : Nat) :
    Gives (evalExpr prog (fuel+1) env (.unary op a)) m (ScalarValue t) := by
  have direct : Gives (do unary op (← evalExpr prog fuel env a)) m (ScalarValue t) := by
    apply (arg.value fuel).bind
    intro v hv
    obtain ⟨w, hw, run⟩ := scalarUnary hv checked
    rw [run]
    exact Gives.pure m hw
  have tested : Gives (do testedResult op (← evalResult prog fuel env a) (destroy prog fuel))
      m (ScalarValue t) := by
    apply (arg.result fuel).bind
    rintro _ ⟨v⟩
    exact testedScalar v checked
  cases a <;> cases op <;> first | exact direct.nested 1 | exact tested.nested 1

theorem loadPair {prog : Program} {env : Env} {m : Machine} {ta tb oa ob}
    (left : OperandAt m ta oa) (right : OperandAt m tb ob) (fuel : Nat) :
    Gives (loadFirst Operand.rank (loadOperand prog fuel env) [oa, ob]) m
      (fun vs => ∃ a b, vs = [a, b] ∧ ScalarValue ta a ∧ ScalarValue tb b) := by
  simp only [loadFirst, List.all_cons, left.rank, right.rank, List.all_nil,
    BEq.rfl, Bool.and_self, ite_true, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  obtain ⟨a, ha, readA⟩ := left.load prog fuel env
  obtain ⟨b, hb, readB⟩ := right.load prog fuel env
  exact ⟨[a,b], ⟨a, b, rfl, ha, hb⟩, readA.bind (readB.bind (ReadOnly.pure [a,b] m))⟩

theorem arithmeticStep {prog : Program} {env : Env} {m : Machine}
    {op a b ta tb t} (left : ScalarEvaluation prog env m a ta)
    (right : ScalarEvaluation prog env m b tb) (arith : op ≠ .and ∧ op ≠ .or)
    (checked : binaryTy op ta tb = .ok t) (fuel : Nat) :
    Gives (evalExpr prog (fuel+1) env (.binary op a b)) m (ScalarValue t) := by
  have step : Gives (do
      let os := [← evalOperand prog fuel env a, ← evalOperand prog fuel env b]
      let [x,y] ← loadFirst Operand.rank (loadOperand prog fuel env) os | stuck "two operands"
      binary op x y) m (ScalarValue t) := by
    apply (left.operand fuel).bind
    intro oa ha
    apply (right.operand fuel).bind
    intro ob hb
    apply (loadPair ha hb fuel).bind
    rintro _ ⟨x, y, rfl, hx, hy⟩
    obtain ⟨w, hw, run⟩ := scalarBinary hx hy arith checked
    change Gives (binary op x y) m (ScalarValue t)
    rw [run]
    exact Gives.pure m hw
  cases op <;> first | exact step.nested 1 | exact (arith.1 rfl).elim | exact (arith.2 rfl).elim

theorem logicTypes {op ta tb t} (logic : op = .and ∨ op = .or)
    (a : ta = .int ∨ ta = .bool) (b : tb = .int ∨ tb = .bool)
    (checked : binaryTy op ta tb = .ok t) : ta = t ∧ tb = t := by
  rcases logic with rfl | rfl <;> rcases a with rfl | rfl <;> rcases b with rfl | rfl <;>
    cases checked <;> exact ⟨rfl, rfl⟩

end ScalarEval

open ScalarEval

/-- All the evaluation forms of a well-typed scalar expression preserve
its type at any fuel and depth. Successful evaluation leaves the machine
unchanged. All owned scalar slots can be kept live throughout this fragment. -/
theorem evalScalarTyped {prog live s env m e t} (agree : FrameAgrees prog live s env m)
    (use : ∀ x, live x []) (typed : ScalarTyped s.vars e t) :
    ScalarEvaluation prog env m e t := by
  induction typed with
  | int n =>
    apply ScalarEvaluation.ofValue agree use (.int n)
    exact fun fuel => ⟨_, .int n, fun _ => readInt ..⟩
  | bool b =>
    apply ScalarEvaluation.ofValue agree use (.bool b)
    exact fun fuel => ⟨_, .bool b, fun _ => readBool ..⟩
  | var found scalar init =>
    obtain ⟨b, w, name, slot, type⟩ := typedVariableSlot agree use found scalar (init trivial)
    apply ScalarEvaluation.ofValue agree use (.var found scalar init)
    intro fuel
    cases fuel with
    | zero => exact Gives.out m type
    | succ n => exact ⟨w, type, ((readVariableRef name prog n m).bind (readSlot slot type)).nested 1⟩
  | unary arg checked ih =>
    have typed := ScalarTypedAs.unary arg checked
    apply ScalarEvaluation.ofValue agree use typed
    intro fuel
    cases fuel with
    | zero => obtain ⟨w, hw⟩ := scalarInhabited typed.scalar; exact Gives.out m hw
    | succ n => exact unaryStep ih checked n
  | binary left right checked ha hb =>
    rename_i op a b ta tb result
    have typed := ScalarTypedAs.binary left right checked
    apply ScalarEvaluation.ofValue agree use typed
    intro fuel
    cases fuel with
    | zero => obtain ⟨w, hw⟩ := scalarInhabited typed.scalar; exact Gives.out m hw
    | succ n =>
      by_cases logic : op = .and ∨ op = .or
      · obtain ⟨hta, htb⟩ := logicTypes logic left.scalar right.scalar checked
        subst ta
        subst tb
        have noCopy : copiedTest prog a = none := by cases left <;> rfl
        rcases logic with rfl | rfl
        · exact (evalLogicScalar false ha hb left.scalar noCopy n).nested 1
        · exact (evalLogicScalar true ha hb left.scalar noCopy n).nested 1
      · exact arithmeticStep ha hb ⟨fun h => logic (.inl h), fun h => logic (.inr h)⟩ checked n

end MojoGrimoire.Soundness
