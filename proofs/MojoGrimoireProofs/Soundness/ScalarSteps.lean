import MojoGrimoireProofs.Soundness.BinaryRuns
import MojoGrimoireProofs.Soundness.LiteralRuns
import MojoGrimoireProofs.Soundness.ScalarFrame

/-!
One step of the evaluation of a scalar expression whose operands run: an
expression that is evaluated whole, a unary operator, and an arithmetic or
comparison operator. The induction over the expression is in
`MojoGrimoireProofs.Soundness.ScalarEval`.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

namespace ScalarEval

/-- An expression that is neither a place nor a call gives its value as
its result and as its operand. -/
theorem ofValue {prog : Program} {ctx : EvalContext prog} {vars env e t}
    (direct : ∀ n, evalResult prog (n + 1) env e = nested 1 (do pure (.value (← evalExpr prog n env e))) ∧
      evalOperand prog (n + 1) env e = nested 1 (do pure (Operand.ofResult (← evalResult prog n env e))))
    (run : ∀ {building : Bool} fuel (m : Machine), ctx.ready fuel → ScalarFrameAt ctx.parts prog m.store vars env building →
      Executes (evalExpr prog fuel env e) m (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store)) :
    ScalarRunsAt prog ctx vars env e t := by
  have result {building : Bool} (fuel : Nat) (m : Machine) (calls : ctx.ready fuel)
      (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
      Executes (evalResult prog fuel env e) m (fun r store => Returns t r ∧ OverwritesAt ctx.fields env m.store store) := by
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [(direct n).1]
      exact ((run n m (ctx.mono calls (Nat.le_succ n)) frame).bind fun v _ ⟨hv, grown⟩ =>
        Executes.pure ⟨⟨v, rfl, hv⟩, grown⟩).nested 1
  intro building fuel m calls frame
  refine ⟨run fuel m calls frame, ?_, result fuel m calls frame⟩
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [(direct n).2]
    exact ((result n m (ctx.mono calls (Nat.le_succ n)) frame).bind fun r _ ⟨⟨v, eq, hv⟩, grown⟩ =>
      Executes.pure ⟨eq ▸ .val hv, grown⟩).nested 1

theorem testedScalar {prog : Program} {fuel : Nat} {m : Machine} {op ta t v} (plain : noCast op = true)
    (arg : ScalarValue ta v) (checked : unaryTy op ta = .ok t) :
    Gives (testedResult op (.value v) (destroy prog fuel)) m (ValueOf t) := by
  obtain ⟨w, hw, run⟩ := scalarUnary plain arg checked
  simp only [testedResult, run, pure_bind]
  exact ⟨w, hw.valueOf, (destroyScalar arg prog fuel m).bind (ReadOnly.pure w m)⟩

/-- A place located as an operand of a scalar type is read as a scalar of the
type. -/
theorem readPlaceResult {prog : Program} {ctx : EvalContext prog} {vars env} {p : Place} {ta : Ty}
    (arg : ScalarRunsAt prog ctx vars env (.place p) ta) (scalar : ta = .int ∨ ta = .bool) (fuel : Nat) (m : Machine)
    (calls : ctx.ready (fuel + 1)) (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (do (← placeResult prog fuel env p).read) m
      (fun v store => ScalarValue ta v ∧ OverwritesAt ctx.fields env m.store store) := by
  have located := (arg (fuel + 1) m calls frame).operand
  rw [evalOperand_place] at located
  refine ((located.unnested 1).unmap Operand.ofResult).bind fun result s ⟨held, grown⟩ => ?_
  cases result with
  | value v => cases held with | val typed => exact Executes.pure ⟨typed.scalar scalar, grown⟩
  | ref ref =>
    cases held with
    | loc slot part typed => exact (readPart slot part typed).executes.weaken fun _ _ ⟨eq, same⟩ => eq ▸ same ▸ ⟨typed, grown⟩

theorem unaryStep {prog : Program} {ctx : EvalContext prog} {vars env} {op a ta t} (arg : ScalarRunsAt prog ctx vars env a ta)
    (scalar : ta = .int ∨ ta = .bool) (plain : noCast op = true) (checked : unaryTy op ta = .ok t) (fuel : Nat) (m : Machine)
    (ready : ctx.ready (fuel + 1)) (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (evalExpr prog (fuel + 1) env (.unary op a)) m
      (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
  have calls := ctx.mono ready (Nat.le_succ fuel)
  have run := arg fuel m calls frame
  have direct : Executes (do unary op (← evalExpr prog fuel env a)) m
      (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
    apply run.value.bind
    rintro v _ ⟨hv, grown⟩
    obtain ⟨w, hw, eval⟩ := scalarUnary plain (hv.scalar scalar) checked
    rw [eval]
    exact Executes.pure ⟨hw.valueOf, grown⟩
  have tested : Executes (do testedResult op (← evalResult prog fuel env a) (destroy prog fuel))
      m (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
    apply run.result.bind
    rintro _ state ⟨⟨v, rfl, hv⟩, grown⟩
    exact (testedScalar plain (hv.scalar scalar) checked).exec.weaken fun _ _ ⟨hw, more⟩ =>
      ⟨hw, grown.trans more⟩
  have readUnary (p : Place) (place : a = .place p) : Executes (do unary op (← (← placeResult prog fuel env p).read)) m
      (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
    subst place
    have located := (readPlaceResult arg scalar fuel m ready frame).bind (f := unary op)
      (post := fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) fun v s ⟨typed, grown⟩ => by
        obtain ⟨w, hw, eval⟩ := scalarUnary plain typed checked
        rw [eval]
        exact Executes.pure ⟨hw.valueOf, grown⟩
    simpa only [bind_assoc] using located
  cases op with
  | invert =>
    have inverted : Executes (do invertedResult prog (callFun prog fuel · ·) (destroy prog fuel) (← evalResult prog fuel env a))
        m (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
      apply run.result.bind
      rintro _ state ⟨⟨v, rfl, hv⟩, grown⟩
      obtain ⟨w, hw, eval⟩ := scalarUnary plain (hv.scalar scalar) checked
      have hsv := hv.scalar scalar
      cases hsv <;>
        (simp only [invertedResult, invertedValue, eval]
         exact Executes.pure ⟨hw.valueOf, grown⟩)
    cases a <;> exact inverted.nested 1
  | _ =>
    cases a
    case place p =>
      first
        | exact direct.nested 1
        | exact (readUnary p rfl).nested 1
    all_goals first | exact direct.nested 1 | exact tested.nested 1

/-- An arithmetic or comparison operation on well-typed scalar operands
gives a value of its type, by the order of `binaryOrder`: each operand,
located or evaluated, keeps its type in the store that the later one
leaves. -/
theorem arithmeticStep {prog : Program} {ctx : EvalContext prog} {vars env} {op a b ta tb t}
    (left : ScalarRunsAt prog ctx vars env a ta) (right : ScalarRunsAt prog ctx vars env b tb)
    (sa : ta = .int ∨ ta = .bool) (sb : tb = .int ∨ tb = .bool) (arith : op ≠ .and ∧ op ≠ .or)
    (notMat : op ≠ .matMul) (checked : binaryTy op ta tb = .ok t) (fuel : Nat) (m : Machine) (calls : ctx.ready fuel)
    (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (evalExpr prog (fuel + 1) env (.binary op a b)) m
      (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
  refine RunsAs.executes (binaryOrder
    (Pa := fun oa s => OperandAt s.store ta oa ∧ OverwritesAt ctx.fields env m.store s.store)
    (Pb := fun oa ob s => OperandAt s.store ta oa ∧ OperandAt s.store tb ob ∧ OverwritesAt ctx.fields env m.store s.store)
    arith (left fuel m calls frame).operand.runs
    (fun oa s ⟨ha, e1⟩ => (right fuel s calls (frame.overwrite e1 (.inr (ctx.accepted calls)))).operand.runs.weaken
      fun _ _ ⟨hb, e2⟩ => ⟨ha.overwrite e2, hb, e1.trans e2⟩)
    (fun _ _ _ _ _ ⟨ha, hb, _⟩ => ⟨⟨ta, ha, sa⟩, ⟨tb, hb, sb⟩⟩) fun oa _ ob s _ ⟨ha, hb, grown⟩ constant => ?_)
  exact (Soundness.scalarBinary constant (ha.value sa) (hb.value sb) arith notMat checked s).weaken
    fun w _ ⟨hw, same⟩ => ⟨hw.valueOf, same ▸ grown⟩

theorem logicTypes {op ta tb t} (logic : op = .and ∨ op = .or)
    (a : ta = .int ∨ ta = .bool) (b : tb = .int ∨ tb = .bool)
    (checked : binaryTy op ta tb = .ok t) : ta = t ∧ tb = t := by
  rcases logic with rfl | rfl <;> rcases a with rfl | rfl <;> rcases b with rfl | rfl <;>
    cases checked <;> exact ⟨rfl, rfl⟩

end ScalarEval

end MojoGrimoire.Soundness
