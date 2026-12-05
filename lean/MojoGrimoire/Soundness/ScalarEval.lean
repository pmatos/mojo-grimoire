import MojoGrimoire.Soundness.ScalarCallValue
import MojoGrimoire.Soundness.ScalarFrame

/-!
Preservation for scalar expression evaluation at every fuel and available
stack depth, including delayed operand loads, short-circuiting and calls.
Operands run from left to right, each from the store that the one before
it leaves. A call extends the store and keeps every cell it had, so the
frame holds for each later operand, and a variable located before a call
is read after it with the value the frame gives.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The expression `e` runs at every fuel at which every function is safe
to call with less fuel, from every store where the frame of `vars` and
`env` holds, and gives a value, an operand and a result of the type `t`. -/
def ScalarRuns (prog : Program) (vars : List VarState) (env : Env) (e : Expr) (t : Ty) : Prop :=
  ∀ fuel m, SafeCalls prog fuel → ScalarFrame m.store vars env → ScalarEvaluation prog fuel env m e t

namespace ScalarEval

/-- An expression that is neither a place nor a call gives its value as
its result and as its operand. -/
theorem ofValue {prog : Program} {vars env e t} (value : ValueTy t)
    (direct : ∀ n, evalResult prog (n + 1) env e = nested 1 (do pure (.value (← evalExpr prog n env e))) ∧
      evalOperand prog (n + 1) env e = nested 1 (do pure (Operand.ofResult (← evalResult prog n env e))))
    (run : ∀ fuel (m : Machine), SafeCalls prog fuel → ScalarFrame m.store vars env →
      Executes (evalExpr prog fuel env e) m (fun v store => ValueOf t v ∧ Extends m.store store)) :
    ScalarRuns prog vars env e t := by
  obtain ⟨w, hw⟩ := valueInhabited value
  have result (fuel : Nat) (m : Machine) (calls : SafeCalls prog fuel)
      (frame : ScalarFrame m.store vars env) :
      Executes (evalResult prog fuel env e) m (fun r store => Returns t r ∧ Extends m.store store) := by
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [(direct n).1]
      exact ((run n m (calls.mono (Nat.le_succ n)) frame).bind fun v _ ⟨hv, grown⟩ =>
        Executes.pure ⟨⟨v, rfl, hv⟩, grown⟩).nested 1
  intro fuel m calls frame
  refine ⟨run fuel m calls frame, ?_, result fuel m calls frame⟩
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [(direct n).2]
    exact ((result n m (calls.mono (Nat.le_succ n)) frame).bind fun r _ ⟨⟨v, eq, hv⟩, grown⟩ =>
      Executes.pure ⟨eq ▸ .val hv, grown⟩).nested 1

theorem testedScalar {prog : Program} {fuel : Nat} {m : Machine} {op ta t v}
    (arg : ScalarValue ta v) (checked : unaryTy op ta = .ok t) :
    Gives (testedResult op (.value v) (destroy prog fuel)) m (ValueOf t) := by
  obtain ⟨w, hw, run⟩ := scalarUnary arg checked
  simp only [testedResult, run, pure_bind]
  exact ⟨w, hw.valueOf, (destroyScalar arg prog fuel m).bind (ReadOnly.pure w m)⟩

theorem unaryStep {prog : Program} {vars env} {op a ta t} (arg : ScalarRuns prog vars env a ta)
    (scalar : ta = .int ∨ ta = .bool) (checked : unaryTy op ta = .ok t) (fuel : Nat) (m : Machine)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    Executes (evalExpr prog (fuel + 1) env (.unary op a)) m
      (fun v store => ValueOf t v ∧ Extends m.store store) := by
  have run := arg fuel m calls frame
  have direct : Executes (do unary op (← evalExpr prog fuel env a)) m
      (fun v store => ValueOf t v ∧ Extends m.store store) := by
    apply run.value.bind
    rintro v _ ⟨hv, grown⟩
    obtain ⟨w, hw, eval⟩ := scalarUnary (hv.scalar scalar) checked
    rw [eval]
    exact Executes.pure ⟨hw.valueOf, grown⟩
  have tested : Executes (do testedResult op (← evalResult prog fuel env a) (destroy prog fuel))
      m (fun v store => ValueOf t v ∧ Extends m.store store) := by
    apply run.result.bind
    rintro _ state ⟨⟨v, rfl, hv⟩, grown⟩
    exact (testedScalar (hv.scalar scalar) checked).exec.weaken fun _ _ ⟨hw, more⟩ =>
      ⟨hw, grown.trans more⟩
  cases a <;> cases op <;> first | exact direct.nested 1 | exact tested.nested 1

theorem loadPair {prog : Program} {env : Env} {m : Machine} {ta tb oa ob}
    (left : OperandAt m.store ta oa) (right : OperandAt m.store tb ob) (fuel : Nat) :
    Gives (loadFirst Operand.rank (loadOperand prog fuel env) [oa, ob]) m
      (fun vs => ∃ a b, vs = [a, b] ∧ ValueOf ta a ∧ ValueOf tb b) := by
  simp only [loadFirst, List.all_cons, left.rank, right.rank, List.all_nil,
    BEq.rfl, Bool.and_self, ite_true, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  obtain ⟨a, ha, readA⟩ := left.load prog fuel env
  obtain ⟨b, hb, readB⟩ := right.load prog fuel env
  exact ⟨[a,b], ⟨a, b, rfl, ha, hb⟩, readA.bind (readB.bind (ReadOnly.pure [a,b] m))⟩

theorem arithmeticStep {prog : Program} {vars env} {op a b ta tb t}
    (left : ScalarRuns prog vars env a ta) (right : ScalarRuns prog vars env b tb)
    (sa : ta = .int ∨ ta = .bool) (sb : tb = .int ∨ tb = .bool) (arith : op ≠ .and ∧ op ≠ .or)
    (checked : binaryTy op ta tb = .ok t) (fuel : Nat) (m : Machine) (calls : SafeCalls prog fuel)
    (frame : ScalarFrame m.store vars env) :
    Executes (evalExpr prog (fuel + 1) env (.binary op a b)) m
      (fun v store => ValueOf t v ∧ Extends m.store store) := by
  have step : Executes (do
      let os := [← evalOperand prog fuel env a, ← evalOperand prog fuel env b]
      let [x,y] ← loadFirst Operand.rank (loadOperand prog fuel env) os | stuck "two operands"
      binary op x y) m (fun v store => ValueOf t v ∧ Extends m.store store) := by
    apply (left fuel m calls frame).operand.bind
    rintro oa s1 ⟨ha, e1⟩
    apply (right fuel s1 calls (frame.extend e1)).operand.bind
    rintro ob s2 ⟨hb, e2⟩
    apply (loadPair (ha.extend e2) hb fuel).exec.bind
    rintro _ s3 ⟨⟨x, y, rfl, hx, hy⟩, e3⟩
    obtain ⟨w, hw, run⟩ := scalarBinary (hx.scalar sa) (hy.scalar sb) arith checked
    change Executes (binary op x y) s3 _
    rw [run]
    exact Executes.pure ⟨hw.valueOf, e1.trans (e2.trans e3)⟩
  cases op <;> first | exact step.nested 1 | exact (arith.1 rfl).elim | exact (arith.2 rfl).elim

theorem logicTypes {op ta tb t} (logic : op = .and ∨ op = .or)
    (a : ta = .int ∨ ta = .bool) (b : tb = .int ∨ tb = .bool)
    (checked : binaryTy op ta tb = .ok t) : ta = t ∧ tb = t := by
  rcases logic with rfl | rfl <;> rcases a with rfl | rfl <;> rcases b with rfl | rfl <;>
    cases checked <;> exact ⟨rfl, rfl⟩

end ScalarEval

open ScalarEval

/-- All the evaluation forms of a well-typed scalar expression preserve
its type at any fuel and depth, when every function is safe to call with
less fuel. Successful evaluation keeps every cell of the store, so the
frame holds after it. All owned scalar slots can be kept live throughout
this fragment. -/
theorem evalScalarTyped {prog : Program} {vars env e t} (typed : ScalarTyped prog vars e t) :
    ScalarRuns prog vars env e t := by
  induction typed with
  | int n =>
    exact ofValue (.inl rfl) (fun _ => ⟨rfl, rfl⟩) fun fuel m _ _ =>
      Gives.exec ⟨_, (ScalarValue.int n).valueOf, fun _ => readInt ..⟩
  | bool b =>
    exact ofValue (.inr (.inl rfl)) (fun _ => ⟨rfl, rfl⟩) fun fuel m _ _ =>
      Gives.exec ⟨_, (ScalarValue.bool b).valueOf, fun _ => readBool ..⟩
  | @var x v found scalar init =>
    intro fuel m calls frame
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookup (List.mem_of_find?_eq_some found)
    have hw := cell.full (init trivial)
    rw [name] at lookup
    have value (k : Nat) : Gives (evalExpr prog k env (.place (.var x))) m (ValueOf v.ty) := by
      cases k with
      | zero => exact Gives.out m hw.valueOf
      | succ n => exact ⟨w, hw.valueOf, ((readVariableRef lookup prog n m).bind (readRoot slot hw)).nested 1⟩
    refine ⟨(value fuel).exec, ?_, ?_⟩
    · cases fuel with
      | zero => exact Executes.out _ _
      | succ n =>
        have read : ReadOnly (do pure (Operand.loc (← placeRef prog n env (.var x)))) m
            (Operand.loc ⟨loc, []⟩) :=
          (readVariableRef lookup prog n m).bind (ReadOnly.pure (Operand.loc ⟨loc, []⟩) m)
        exact (Gives.exec (q := OperandAt m.store v.ty) ⟨_, OperandAt.loc slot hw, read.nested 1⟩).weaken
          fun _ _ ⟨h, grown⟩ => ⟨h.extend grown, grown⟩
    · cases fuel with
      | zero => exact Executes.out _ _
      | succ n =>
        exact Gives.exec (((value n).bind fun v h => Gives.pure (post := Returns _) m ⟨v, rfl, h⟩).nested 1)
  | call callee _ _ =>
    intro fuel m calls _
    exact ScalarEvaluation.call callee calls
  | @unary op a ta t arg checked ih =>
    have scalar := unaryTy_scalar arg.valueTy checked
    apply ofValue (e := .unary op a) (ScalarTypedAs.unary arg checked).valueTy (fun _ => ⟨rfl, rfl⟩)
    intro fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n => exact unaryStep ih scalar checked n m (calls.mono (Nat.le_succ n)) frame
  | @binary op a b ta tb t left right checked ihl ihr =>
    obtain ⟨sa, sb⟩ := binaryTy_scalar left.valueTy right.valueTy checked
    apply ofValue (e := .binary op a b) (ScalarTypedAs.binary left right checked).valueTy
      (fun _ => ⟨rfl, rfl⟩)
    intro fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have calls := calls.mono (Nat.le_succ n)
      by_cases logic : op = .and ∨ op = .or
      · obtain ⟨hta, htb⟩ := logicTypes logic sa sb checked
        subst ta
        subst tb
        have noCopy : copiedTest prog a = none := by cases left <;> rfl
        have run (isOr : Bool) := evalLogicScalar (env := env) isOr sa noCopy n
          (fun k eq => (ihl k m (calls.mono (by omega)) frame).operand)
          (fun k eq state grown => (ihr k state (calls.mono (by omega)) (frame.extend grown)).value)
        rcases logic with rfl | rfl
        · exact (run false).nested 1
        · exact (run true).nested 1
      · exact arithmeticStep ihl ihr sa sb ⟨fun h => logic (.inl h), fun h => logic (.inr h)⟩
          checked n m calls frame

end MojoGrimoire.Soundness
