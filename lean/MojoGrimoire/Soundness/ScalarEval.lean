import MojoGrimoire.Soundness.ListLen
import MojoGrimoire.Soundness.ScalarFrame

/-!
Preservation for scalar expression evaluation at every fuel and available
stack depth, including delayed operand loads, short-circuiting and calls.
Operands run from left to right, each from the store that the one before
it leaves, in the orders of `MojoGrimoire.Soundness.ScalarOrder`. A call
overwrites the store: it keeps every cell it had but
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

/-- An arithmetic or comparison operation on well-typed scalar operands
gives a value of its type, by the order of `binaryOrder`: each operand,
located or evaluated, keeps its type in the store that the later one
leaves. -/
theorem arithmeticStep {prog : Program} {vars env} {op a b ta tb t}
    (left : ScalarRuns prog vars env a ta) (right : ScalarRuns prog vars env b tb)
    (sa : ta = .int ∨ ta = .bool) (sb : tb = .int ∨ tb = .bool) (arith : op ≠ .and ∧ op ≠ .or)
    (checked : binaryTy op ta tb = .ok t) (fuel : Nat) (m : Machine) (calls : SafeCalls prog fuel)
    (frame : ScalarFrame m.store vars env) :
    Executes (evalExpr prog (fuel + 1) env (.binary op a b)) m
      (fun v store => ValueOf t v ∧ Overwrites env m.store store) := by
  refine RunsAs.executes (binaryOrder
    (Pa := fun oa s => OperandAt s.store ta oa ∧ Overwrites env m.store s.store)
    (Pb := fun oa ob s => OperandAt s.store ta oa ∧ OperandAt s.store tb ob ∧ Overwrites env m.store s.store)
    arith (left fuel m calls frame).operand.runs
    (fun oa s ⟨ha, e1⟩ => (right fuel s calls (frame.overwrite e1)).operand.runs.weaken
      fun _ _ ⟨hb, e2⟩ => ⟨ha.overwrite e2, hb, e1.trans e2⟩)
    (fun _ _ _ _ _ ⟨ha, hb, _⟩ => ⟨⟨ta, ha, sa⟩, ⟨tb, hb, sb⟩⟩) fun oa _ ob s _ ⟨ha, hb, grown⟩ => ?_)
  obtain ⟨w, hw, run⟩ := scalarBinary (ha.value sa) (hb.value sb) arith checked
  rw [run]
  exact RunsAs.pure ⟨hw.valueOf, grown⟩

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
    have hw := (cell.full (init trivial)).toScalar scalar
    rw [name] at lookup
    have value (k : Nat) : Gives (evalExpr prog k env (.place (.var x))) m (ValueOf v.ty) := by
      cases k with
      | zero => exact Gives.out m hw.valueOf
      | succ n => exact ⟨w, hw.valueOf, ((readVariableRef lookup prog n m).bind (readRoot slot hw)).nested 1⟩
    refine ⟨(value fuel).exec, ?_, ?_⟩
    · exact (Gives.exec (q := OperandAt m.store v.ty)
        ⟨_, OperandAt.loc slot hw, operandVar lookup prog fuel m⟩).weaken
          fun _ _ ⟨h, grown⟩ => ⟨h.overwrite grown, grown⟩
    · cases fuel with
      | zero => exact Executes.out _ _
      | succ n =>
        exact Gives.exec (((value n).bind fun v h => Gives.pure (post := Returns _) m ⟨v, rfl, h⟩).nested 1)
  | call callee _ _ arity typed places exclusive ih =>
    intro fuel m calls frame
    refine ScalarEvaluation.call callee ⟨arity, fun a mem => ?_, typed, ih, places, exclusive⟩ calls frame
    obtain ⟨prm, hp⟩ := exists_zip_of_mem_left arity mem
    exact (typed a prm hp).scalarExpr
  | len noStructs builtin _ arg ih =>
    exact fun fuel m calls frame => ScalarEvaluation.len noStructs builtin lenOf_int fun j lt =>
      evalListArg_int j arg ih (calls.mono (Nat.le_of_lt lt)) frame
  | lenList noStructs builtin _ found list init =>
    intro fuel m calls frame
    obtain ⟨_, es, -, -, read⟩ := lenArg_list (prog := prog) frame found list (init trivial)
    exact ScalarEvaluation.len (P := (· = .list es)) noStructs builtin (fun _ h => ⟨es.length, by rw [h]; rfl⟩)
      fun j _ => Gives.exec ⟨_, rfl, read j⟩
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
          | len noStructs | lenList noStructs => exact copiedTest_nil noStructs _
          | _ => rfl
        have run (isOr : Bool) : Executes (evalLogic prog n env isOr a b [] []) m
            (fun w store => ValueOf t w ∧ Overwrites env m.store store) := by
          cases n with
          | zero => exact Executes.out _ _
          | succ k =>
            have calls := calls.mono (Nat.le_succ k)
            refine RunsAs.executes (logicOrder
              (Pa := fun oa s => OperandAt s.store t oa ∧ Overwrites env m.store s.store) noCopy
              (ihl k m calls frame).operand.runs (fun _ _ ⟨ha, _⟩ => ⟨t, ha, sa⟩)
              (fun _ _ ⟨ha, grown⟩ _ => ⟨(ha.value sa).valueOf, grown⟩)
              fun _ s ⟨_, grown⟩ _ => ?_)
            exact (ihr k s calls (frame.overwrite grown)).value.runs.weaken
              fun _ _ ⟨hw, more⟩ => ⟨hw, grown.trans more⟩
        rcases logic with rfl | rfl
        · exact (run false).nested 1
        · exact (run true).nested 1
      · exact arithmeticStep ihl ihr sa sb ⟨fun h => logic (.inl h), fun h => logic (.inr h)⟩
          checked n m calls frame

end MojoGrimoire.Soundness
