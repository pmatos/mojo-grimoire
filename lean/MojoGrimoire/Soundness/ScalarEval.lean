import MojoGrimoire.Soundness.ScalarCallValue
import MojoGrimoire.Soundness.ScalarFrame

/-!
Preservation for scalar expression evaluation at every fuel and available
stack depth, including delayed operand loads, short-circuiting and calls.
Operands run from left to right, each from the store that the one before
it leaves. A call overwrites the store: it keeps every cell it had but
those of variables passed `mut`, which hold scalars of the same types,
so the frame holds for each later operand, and a variable located before
a call is read after it with a value of its type.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace ScalarEval

/-- An expression that is neither a place nor a call gives its value as
its result and as its operand. -/
theorem ofValue {prog : Program} {vars env e t}
    (direct : ∀ n, evalResult prog (n + 1) env e = nested 1 (do pure (.value (← evalExpr prog n env e))) ∧
      evalOperand prog (n + 1) env e = nested 1 (do pure (Operand.ofResult (← evalResult prog n env e))))
    (run : ∀ fuel (m : Machine), SafeCalls prog fuel → ScalarFrame m.store vars env →
      Executes (evalExpr prog fuel env e) m (fun v store => ValueOf t v ∧ Overwrites env m.store store)) :
    ScalarRuns prog vars env e t := by
  have result (fuel : Nat) (m : Machine) (calls : SafeCalls prog fuel)
      (frame : ScalarFrame m.store vars env) :
      Executes (evalResult prog fuel env e) m (fun r store => Returns t r ∧ Overwrites env m.store store) := by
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
      (fun v store => ValueOf t v ∧ Overwrites env m.store store) := by
  have run := arg fuel m calls frame
  have direct : Executes (do unary op (← evalExpr prog fuel env a)) m
      (fun v store => ValueOf t v ∧ Overwrites env m.store store) := by
    apply run.value.bind
    rintro v _ ⟨hv, grown⟩
    obtain ⟨w, hw, eval⟩ := scalarUnary (hv.scalar scalar) checked
    rw [eval]
    exact Executes.pure ⟨hw.valueOf, grown⟩
  have tested : Executes (do testedResult op (← evalResult prog fuel env a) (destroy prog fuel))
      m (fun v store => ValueOf t v ∧ Overwrites env m.store store) := by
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
      (fun v store => ValueOf t v ∧ Overwrites env m.store store) := by
  have step : Executes (do
      let os := [← evalOperand prog fuel env a, ← evalOperand prog fuel env b]
      let [x,y] ← loadFirst Operand.rank (loadOperand prog fuel env) os | stuck "two operands"
      binary op x y) m (fun v store => ValueOf t v ∧ Overwrites env m.store store) := by
    apply (left fuel m calls frame).operand.bind
    rintro oa s1 ⟨ha, e1⟩
    apply (right fuel s1 calls (frame.overwrite e1)).operand.bind
    rintro ob s2 ⟨hb, e2⟩
    apply (loadPair (ha.overwrite e2) hb fuel).exec.bind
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
less fuel. Successful evaluation overwrites the store for the variables,
so the frame holds after it. -/
theorem evalScalarTyped {prog : Program} {vars env e t} (typed : ScalarTyped prog vars e t) :
    ScalarRuns prog vars env e t := by
  induction typed with
  | int n =>
    exact ofValue (fun _ => ⟨rfl, rfl⟩) fun fuel m _ _ =>
      Gives.exec ⟨_, (ScalarValue.int n).valueOf, fun _ => readInt ..⟩
  | bool b =>
    exact ofValue (fun _ => ⟨rfl, rfl⟩) fun fuel m _ _ =>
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
          fun _ _ ⟨h, grown⟩ => ⟨h.overwrite grown, grown⟩
    · cases fuel with
      | zero => exact Executes.out _ _
      | succ n =>
        exact Gives.exec (((value n).bind fun v h => Gives.pure (post := Returns _) m ⟨v, rfl, h⟩).nested 1)
  | call callee _ _ _ _ arity typed places exclusive ih =>
    intro fuel m calls frame
    refine ScalarEvaluation.call callee ⟨arity, fun a mem => ?_, typed, ih, places, exclusive⟩ calls frame
    obtain ⟨prm, hp⟩ := exists_zip_of_mem_left arity mem
    exact (typed a prm hp).scalarExpr
  | @unary op a ta t arg checked ih =>
    have scalar := unaryTy_scalar arg.valueTy checked
    apply ofValue (e := .unary op a) (fun _ => ⟨rfl, rfl⟩)
    intro fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n => exact unaryStep ih scalar checked n m (calls.mono (Nat.le_succ n)) frame
  | @binary op a b ta tb t left right checked ihl ihr =>
    obtain ⟨sa, sb⟩ := binaryTy_scalar left.valueTy right.valueTy checked
    apply ofValue (e := .binary op a b) (fun _ => ⟨rfl, rfl⟩)
    intro fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have calls := calls.mono (Nat.le_succ n)
      by_cases logic : op = .and ∨ op = .or
      · obtain ⟨hta, htb⟩ := logicTypes logic sa sb checked
        subst ta
        subst tb
        have noCopy : copiedTest prog a = none := by
          cases left with
          | call callee => exact copiedTest_nil callee.noStructs _
          | _ => rfl
        have run (isOr : Bool) := evalLogicScalar (env := env) isOr sa noCopy n
          (fun k eq => (ihl k m (calls.mono (by omega)) frame).operand)
          (fun k eq state grown => (ihr k state (calls.mono (by omega)) (frame.overwrite grown)).value)
        rcases logic with rfl | rfl
        · exact (run false).nested 1
        · exact (run true).nested 1
      · exact arithmeticStep ihl ihr sa sb ⟨fun h => logic (.inl h), fun h => logic (.inr h)⟩
          checked n m calls frame

end MojoGrimoire.Soundness
