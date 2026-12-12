import MojoGrimoire.Soundness.FlowLiteral
import MojoGrimoire.Soundness.ListIndex
import MojoGrimoire.Soundness.ScalarPrintValue
import MojoGrimoire.Soundness.ScalarFrame
import MojoGrimoire.Soundness.StructEval
import MojoGrimoire.Soundness.RefRead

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

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace ScalarEval

/-- An expression that is neither a place nor a call gives its value as
its result and as its operand. -/
theorem ofValue {prog : Program} {vars env e t}
    (direct : ∀ n, evalResult prog (n + 1) env e = nested 1 (do pure (.value (← evalExpr prog n env e))) ∧
      evalOperand prog (n + 1) env e = nested 1 (do pure (Operand.ofResult (← evalResult prog n env e))))
    (run : ∀ {building : Bool} fuel (m : Machine), SafeCalls prog fuel → ScalarFrame prog m.store vars env building →
      Executes (evalExpr prog fuel env e) m (fun v store => ValueOf t v ∧ Overwrites env m.store store)) :
    ScalarRuns prog vars env e t := by
  have result {building : Bool} (fuel : Nat) (m : Machine) (calls : SafeCalls prog fuel)
      (frame : ScalarFrame prog m.store vars env building) :
      Executes (evalResult prog fuel env e) m (fun r store => Returns t r ∧ Overwrites env m.store store) := by
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [(direct n).1]
      exact ((run n m (calls.mono (Nat.le_succ n)) frame).bind fun v _ ⟨hv, grown⟩ =>
        Executes.pure ⟨⟨v, rfl, hv⟩, grown⟩).nested 1
  intro building fuel m calls frame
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
    (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store vars env building) :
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
  cases op with
  | invert =>
    have inverted : Executes (do invertedResult prog fuel (← evalResult prog fuel env a))
        m (fun v store => ValueOf t v ∧ Overwrites env m.store store) := by
      apply run.result.bind
      rintro _ state ⟨⟨v, rfl, hv⟩, grown⟩
      cases fuel with
      | zero => exact Executes.out state _
      | succ f =>
        obtain ⟨w, hw, eval⟩ := scalarUnary (hv.scalar scalar) checked
        have hsv := hv.scalar scalar
        cases hsv with
        | int n =>
          simp only [invertedResult, invertedValue, eval]
          exact Executes.pure ⟨hw.valueOf, grown⟩
        | intLit n =>
          simp only [invertedResult, invertedValue, eval]
          exact Executes.pure ⟨hw.valueOf, grown⟩
        | bool b =>
          simp only [invertedResult, invertedValue, eval]
          exact Executes.pure ⟨hw.valueOf, grown⟩
    cases a <;> exact inverted.nested 1
  | _ => cases a <;> first | exact direct.nested 1 | exact tested.nested 1

/-- An arithmetic or comparison operation on well-typed scalar operands
gives a value of its type, by the order of `binaryOrder`: each operand,
located or evaluated, keeps its type in the store that the later one
leaves. -/
theorem arithmeticStep {prog : Program} {vars env} {op a b ta tb t}
    (left : ScalarRuns prog vars env a ta) (right : ScalarRuns prog vars env b tb)
    (sa : ta = .int ∨ ta = .bool) (sb : tb = .int ∨ tb = .bool) (arith : op ≠ .and ∧ op ≠ .or)
    (checked : binaryTy op ta tb = .ok t) (fuel : Nat) (m : Machine) (calls : SafeCalls prog fuel)
    (frame : ScalarFrame prog m.store vars env building) :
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

/-- A literal left operand that decides a logical expression is the
only operand evaluated. Its type comes from the ordinary scalar check. -/
theorem shortLogic {prog : Program} {vars env a b t x}
    (literal : flowLiteral a = some x) (noCopy : copiedTest prog a = none)
    (left : ScalarRuns prog vars env a t) (fuel : Nat) (m : Machine)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store vars env building) :
    Executes (evalLogic prog fuel env x.truth a b [] []) m
      (fun w store => ValueOf t w ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ k =>
    have operand := (left k m (calls.mono (Nat.le_succ k)) frame).operand
    have read := Literal.operand literal (fun n => Literal.literalRead literal n) k
      (prog := prog) (env := env) (m := m)
    apply RunsAs.executes
    refine logicOrder noCopy (operand.withValue read).runs ?_ ?_ ?_
    · rintro _ _ ⟨⟨held, _⟩, rfl⟩
      cases held with
      | val typed =>
        refine ⟨t, .val typed, ?_⟩
        rcases typed with ⟨eq, _⟩ | ty
        · cases x <;> cases eq
        · cases x <;> cases ty <;> simp
    · rintro _ _ ⟨⟨held, grown⟩, rfl⟩ _
      cases held with
      | val typed => exact ⟨typed, grown⟩
    · rintro _ _ ⟨_, rfl⟩ other
      have same : truthOf (Literal.value x) = some x.truth := by cases x <;> rfl
      change truthOf (Literal.value x) = _ at other
      rw [same] at other
      cases hx : x.truth <;> rw [hx] at other <;> contradiction

theorem logicTypes {op ta tb t} (logic : op = .and ∨ op = .or)
    (a : ta = .int ∨ ta = .bool) (b : tb = .int ∨ tb = .bool)
    (checked : binaryTy op ta tb = .ok t) : ta = t ∧ tb = t := by
  rcases logic with rfl | rfl <;> rcases a with rfl | rfl <;> rcases b with rfl | rfl <;>
    cases checked <;> exact ⟨rfl, rfl⟩

end ScalarEval

open ScalarEval

/-- All the evaluation forms of a well-typed expression preserve its type
at any fuel and depth, when every function is safe to call with less
fuel: a scalar expression gives a value of its type, and a construction a
whole value of its struct. Successful evaluation overwrites the store for
the variables, so the frame holds after it. -/
theorem evalTyped {prog : Program} {vars env e t} (typed : ScalarTyped prog vars e t) :
    TypedRuns prog vars env e t := by
  have scalarOnly {e t} (ty : ∀ S, t ≠ .struct S) (h : ScalarRuns prog vars env e t) :
      TypedRuns prog vars env e t := ⟨fun _ => h, fun S eq => absurd eq (ty S)⟩
  have valueNot {t} (value : ValueTy t) : ∀ S, t ≠ .struct S := fun S h => by
    rcases value with v | v | v <;> rw [v] at h <;> cases h
  induction typed with
  | int n =>
    exact scalarOnly (by simp) <| ofValue (e := .int n) (fun _ => ⟨rfl, rfl⟩) fun {_} fuel m _ _ =>
      Gives.exec ⟨_, (ScalarValue.intLit n).valueOf, fun _ => readInt ..⟩
  | bool b =>
    exact scalarOnly (by simp) <| ofValue (e := .bool b) (fun _ => ⟨rfl, rfl⟩) fun {_} fuel m _ _ =>
      Gives.exec ⟨_, (ScalarValue.bool b).valueOf, fun _ => readBool ..⟩
  | @var x v found access scalar init =>
    refine scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h])) ?_
    intro building fuel m calls frame
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookup (List.mem_of_find?_eq_some found) access scalar
    have hw := (cell.full (init trivial)).toScalar scalar
    rw [name] at lookup
    have value (k : Nat) : Gives (evalExpr prog k env (.place (.var x))) m (ValueOf v.ty) := by
      cases k with
      | zero => exact Gives.out m hw.valueOf
      | succ n => exact ⟨w, hw.valueOf, ((readVariableRef lookup prog n m).bind (readRoot slot hw)).nested 1⟩
    refine ⟨(value fuel).exec, ?_, ?_⟩
    · exact (Gives.exec (q := OperandAt m.store v.ty)
        ⟨_, OperandAt.loc slot rfl hw, operandVar lookup prog fuel m⟩).weaken
          fun _ _ ⟨h, grown⟩ => ⟨h.overwrite grown, grown⟩
    · cases fuel with
      | zero => exact Executes.out _ _
      | succ n =>
        exact Gives.exec (((value n).bind fun v h => Gives.pure (post := Returns _) m ⟨v, rfl, h⟩).nested 1)
  | refVar found access scalar init =>
    exact scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h]))
      (refVarRuns found access scalar (init trivial))
  | elem found access list scalar init _ ih =>
    exact scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h]))
      (elemRuns found access list (init trivial) (ih.1 (.inl rfl)))
  | call callee _ result arity typed places exclusive changeable ih =>
    refine scalarOnly (valueNot result) fun {_} fuel m calls frame => ?_
    exact ScalarEvaluation.call callee ⟨arity, typed, ih, places, exclusive, changeable⟩ calls frame
  | len free builtin _ _ ih =>
    exact scalarOnly (by simp) fun {_} fuel m calls frame => ScalarEvaluation.len free builtin lenOf_int
      fun j lt => evalListArg_int j (ih.1 (.inl rfl)) (calls.mono (Nat.le_of_lt lt)) frame
  | lenList free builtin _ found access list init =>
    refine scalarOnly (by simp) ?_
    intro building fuel m calls frame
    obtain ⟨_, es, -, -, read⟩ := lenArg_list (prog := prog) frame found access list (init trivial)
    exact ScalarEvaluation.len (P := (· = .list es)) free builtin (lenOf_list es)
      fun j _ => Gives.exec ⟨_, rfl, read j⟩
  | @unary op a ta t arg notCons checked ih =>
    have value := arg.valueTy notCons
    have scalar := unaryTy_scalar value checked
    have ih : ScalarRuns prog vars env a ta := ih.1 value
    refine scalarOnly (valueNot (by rcases unaryTy_result checked with h | h <;> simp [ValueTy, h])) ?_
    apply ofValue (e := .unary op a) (fun _ => ⟨rfl, rfl⟩)
    intro building fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n => exact unaryStep ih scalar checked n m (calls.mono (Nat.le_succ n)) frame
  | @short op a b t left lc decides ih =>
    have value := left.valueTy lc
    refine scalarOnly (valueNot value) ?_
    apply ofValue (e := .binary op a b) (fun _ => ⟨rfl, rfl⟩)
    intro building fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      cases h : flowLiteral a with
      | none => simp [shortCircuit, h] at decides
      | some x =>
        have run := shortLogic (b := b) h (copiedTest_typed left) (ih.1 value) n m
          (calls.mono (Nat.le_succ n)) frame
        cases hx : x.truth <;> rw [hx] at run <;> simp [shortCircuit, h, hx] at decides <;>
          subst op <;> exact run.nested 1
  | @binary op a b ta tb t left right lc rc checked ihl ihr =>
    have va := left.valueTy lc
    have vb := right.valueTy rc
    obtain ⟨sa, sb⟩ := binaryTy_scalar va vb checked
    have ihl : ScalarRuns prog vars env a ta := ihl.1 va
    have ihr : ScalarRuns prog vars env b tb := ihr.1 vb
    refine scalarOnly (valueNot (by rcases binaryTy_result sa sb checked with h | h <;> simp [ValueTy, h])) ?_
    apply ofValue (e := .binary op a b) (fun _ => ⟨rfl, rfl⟩)
    intro building fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have calls := calls.mono (Nat.le_succ n)
      by_cases logic : op = .and ∨ op = .or
      · obtain ⟨hta, htb⟩ := logicTypes logic sa sb checked
        subst ta
        subst tb
        have noCopy : copiedTest prog a = none := copiedTest_typed left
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
  | field found root param _ typed scalar =>
    exact scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h]))
      (fieldRuns found root param typed scalar)
  | construct found cons noInit _ arity _ ih =>
    exact ⟨fun value => absurd rfl (valueNot value _), fun S eq => by
      cases eq
      exact constructRuns found cons noInit arity ih⟩
  | initializer found cons init eligible _ arity typed places exclusive changeable ih =>
    exact ⟨fun value => absurd rfl (valueNot value _), fun S eq => by
      cases eq
      exact initializerRuns found cons init eligible ⟨arity, typed, ih, places, exclusive, changeable⟩⟩
  | print free builtin _ arity typed scalar ih =>
    refine scalarOnly (by simp) fun {_} fuel m calls frame => ?_
    exact ScalarEvaluation.print free builtin arity
      (fun a t hm => (ih a t hm).1 (by
        rcases scalar t (List.of_mem_zip hm).2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))) scalar calls frame

/-- A well-typed expression of a value type gives a value of its type. -/
theorem evalScalarTyped {prog : Program} {vars env e t} (typed : ScalarTyped prog vars e t)
    (value : ValueTy t) : ScalarRuns prog vars env e t :=
  (evalTyped typed).1 value

end MojoGrimoire.Soundness
