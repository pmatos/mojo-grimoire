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
may change scalar cells and permitted fields, preserving their types.
The frame holds for each later operand. An operand located before a
call still reads a value of its type afterwards.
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

theorem testedScalar {prog : Program} {fuel : Nat} {m : Machine} {op ta t v}
    (arg : ScalarValue ta v) (checked : unaryTy op ta = .ok t) :
    Gives (testedResult op (.value v) (destroy prog fuel)) m (ValueOf t) := by
  obtain ⟨w, hw, run⟩ := scalarUnary arg checked
  simp only [testedResult, run, pure_bind]
  exact ⟨w, hw.valueOf, (destroyScalar arg prog fuel m).bind (ReadOnly.pure w m)⟩

theorem unaryStep {prog : Program} {ctx : EvalContext prog} {vars env} {op a ta t} (arg : ScalarRunsAt prog ctx vars env a ta)
    (scalar : ta = .int ∨ ta = .bool) (checked : unaryTy op ta = .ok t) (fuel : Nat) (m : Machine)
    (calls : ctx.ready fuel) (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (evalExpr prog (fuel + 1) env (.unary op a)) m
      (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
  have run := arg fuel m calls frame
  have direct : Executes (do unary op (← evalExpr prog fuel env a)) m
      (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
    apply run.value.bind
    rintro v _ ⟨hv, grown⟩
    obtain ⟨w, hw, eval⟩ := scalarUnary (hv.scalar scalar) checked
    rw [eval]
    exact Executes.pure ⟨hw.valueOf, grown⟩
  have tested : Executes (do testedResult op (← evalResult prog fuel env a) (destroy prog fuel))
      m (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
    apply run.result.bind
    rintro _ state ⟨⟨v, rfl, hv⟩, grown⟩
    exact (testedScalar (hv.scalar scalar) checked).exec.weaken fun _ _ ⟨hw, more⟩ =>
      ⟨hw, grown.trans more⟩
  cases op with
  | invert =>
    have inverted : Executes (do invertedResult prog fuel (← evalResult prog fuel env a))
        m (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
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
theorem arithmeticStep {prog : Program} {ctx : EvalContext prog} {vars env} {op a b ta tb t}
    (left : ScalarRunsAt prog ctx vars env a ta) (right : ScalarRunsAt prog ctx vars env b tb)
    (sa : ta = .int ∨ ta = .bool) (sb : tb = .int ∨ tb = .bool) (arith : op ≠ .and ∧ op ≠ .or)
    (checked : binaryTy op ta tb = .ok t) (fuel : Nat) (m : Machine) (calls : ctx.ready fuel)
    (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (evalExpr prog (fuel + 1) env (.binary op a b)) m
      (fun v store => ValueOf t v ∧ OverwritesAt ctx.fields env m.store store) := by
  refine RunsAs.executes (binaryOrder
    (Pa := fun oa s => OperandAt s.store ta oa ∧ OverwritesAt ctx.fields env m.store s.store)
    (Pb := fun oa ob s => OperandAt s.store ta oa ∧ OperandAt s.store tb ob ∧ OverwritesAt ctx.fields env m.store s.store)
    arith (left fuel m calls frame).operand.runs
    (fun oa s ⟨ha, e1⟩ => (right fuel s calls (frame.overwrite e1 (.inr (ctx.accepted calls)))).operand.runs.weaken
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

/-- A call site in a typed expression. Descend into operands,
indices and arguments, stopping at any call along the way. -/
inductive CallSite (f : Name) (args : List Expr) : Expr → Prop where
  | here : CallSite f args (.call f args)
  | index {x i} (site : CallSite f args i) : CallSite f args (.place (.index (.var x) i))
  | unary {op a} (site : CallSite f args a) : CallSite f args (.unary op a)
  | left {op a b} (site : CallSite f args a) : CallSite f args (.binary op a b)
  | right {op a b} (site : CallSite f args b) : CallSite f args (.binary op a b)
  | arg {g es a} (mem : a ∈ es) (site : CallSite f args a) : CallSite f args (.call g es)

/-- Only calls in the expression need a rule for entering a body.
Each rule receives the induction hypotheses for the arguments. -/
structure CallSteps (prog : Program) (ctx : EvalContext prog) (vars : List VarState) (env : Env)
    (e : Expr) (policy : CallPolicy := .roots) : Prop where
  ordinary : ∀ {f fd args}, CallSite f args e → ScalarCalleeAt policy.param prog f fd → ArgsRunAt prog ctx vars env fd args policy policy →
    CallRunsAt prog ctx vars env f args (Returns fd.result)
  initializer : ∀ {S sd fd args}, CallSite S args e → findStruct prog S = some sd → constructs prog S = true →
    sd.init = some fd → initializerEligible prog sd fd = true →
    ArgsRunAt prog ctx vars env {fd with params := fd.params.tail} args policy .roots →
    CallRunsAt prog ctx vars env S args (fun r => ∃ v, r = .value v ∧ WholeValue prog (.struct S) v)

/-- The same call rules apply to every subexpression. -/
theorem CallSteps.below {policy prog ctx vars env e a} (steps : CallSteps prog ctx vars env e policy)
    (sub : ∀ {f args}, CallSite f args a → CallSite f args e) : CallSteps prog ctx vars env a policy where
  ordinary site := steps.ordinary (sub site)
  initializer site := steps.initializer (sub site)

/-- Restricting call rules to an argument uses its membership in the
argument list, even when the argument is paired with a parameter. -/
theorem CallSteps.argument {policy prog ctx vars env g es a} (steps : CallSteps prog ctx vars env (.call g es) policy)
    {α : Type} {ps : List α} {p : α} (mem : (a, p) ∈ es.zip ps) : CallSteps prog ctx vars env a policy :=
  steps.below (.arg (List.of_mem_zip mem).1)

/-- All the evaluation forms of a well-typed expression preserve its type
at any depth and fuel admitted by the call rules. A scalar expression
gives a value of its type, and a construction a whole value of its
struct. Both respect the field permissions of the frame. -/
theorem evalTypedAt {policy} {prog : Program} {ctx : EvalContext prog} {vars env e t} (typed : ScalarTypedIn policy prog True vars e t)
    (steps : CallSteps prog ctx vars env e policy) :
    TypedRunsAt prog ctx vars env e t := by
  have scalarOnly {e t} (ty : ∀ S, t ≠ .struct S) (h : ScalarRunsAt prog ctx vars env e t) :
      TypedRunsAt prog ctx vars env e t := ⟨fun _ => h, fun S eq => absurd eq (ty S)⟩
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
    obtain ⟨_, _, _, lookup, slot, read, hw⟩ := frame.lookupScalar found access scalar (init trivial)
    exact readRefVar lookup (.var lookup) lookup slot read hw prog fuel
  | refVar found access scalar init =>
    exact scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h]))
      (refVarRuns found access scalar (init trivial))
  | elem found access list scalar init _ ih =>
    exact scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h]))
      (elemRuns found access list (init trivial) ((ih (steps.below .index)).1 (.inl rfl)))
  | call callee _ result arity typed checked ih =>
    refine scalarOnly (valueNot result) (ScalarEvaluation.call callee.free ?_)
    exact steps.ordinary .here callee
      ⟨arity, typed, fun _ _ mem notF => ih _ _ mem notF (steps.argument mem), checked⟩
  | len free builtin _ _ ih =>
    exact scalarOnly (by simp) fun {_} fuel m calls frame => ScalarEvaluation.len free builtin lenOf_int
      fun j lt => evalListArg_int j ((ih (steps.below (.arg (.head _)))).1 (.inl rfl)) (ctx.mono calls (Nat.le_of_lt lt)) frame
  | lenList free builtin _ found access list init =>
    refine scalarOnly (by simp) ?_
    intro building fuel m calls frame
    obtain ⟨_, es, -, -, read⟩ := lenArg_list (prog := prog) frame found access list (init trivial)
    exact ScalarEvaluation.len (P := (· = .list es)) free builtin (lenOf_list es)
      fun j _ => Gives.exec ⟨_, rfl, read j⟩
  | @unary op a ta t arg notCons checked ih =>
    have value := arg.valueTy notCons
    have scalar := unaryTy_scalar value checked
    have ih : ScalarRunsAt prog ctx vars env a ta := (ih (steps.below .unary)).1 value
    refine scalarOnly (valueNot (by rcases unaryTy_result checked with h | h <;> simp [ValueTy, h])) ?_
    apply ofValue (e := .unary op a) (fun _ => ⟨rfl, rfl⟩)
    intro building fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n => exact unaryStep ih scalar checked n m (ctx.mono calls (Nat.le_succ n)) frame
  | @binary op a b ta tb t left right lc rc checked ihl ihr =>
    have va := left.valueTy lc
    have vb := right.valueTy rc
    obtain ⟨sa, sb⟩ := binaryTy_scalar va vb checked
    have ihl : ScalarRunsAt prog ctx vars env a ta := (ihl (steps.below .left)).1 va
    have ihr : ScalarRunsAt prog ctx vars env b tb := (ihr (steps.below .right)).1 vb
    refine scalarOnly (valueNot (by rcases binaryTy_result sa sb checked with h | h <;> simp [ValueTy, h])) ?_
    apply ofValue (e := .binary op a b) (fun _ => ⟨rfl, rfl⟩)
    intro building fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have calls := ctx.mono calls (Nat.le_succ n)
      by_cases logic : op = .and ∨ op = .or
      · obtain ⟨hta, htb⟩ := logicTypes logic sa sb checked
        subst ta
        subst tb
        have noCopy : copiedTest prog a = none := copiedTest_typed left
        have run (isOr : Bool) : Executes (evalLogic prog n env isOr a b [] []) m
            (fun w store => ValueOf t w ∧ OverwritesAt ctx.fields env m.store store) := by
          cases n with
          | zero => exact Executes.out _ _
          | succ k =>
            have calls := ctx.mono calls (Nat.le_succ k)
            refine RunsAs.executes (logicOrder
              (Pa := fun oa s => OperandAt s.store t oa ∧ OverwritesAt ctx.fields env m.store s.store) noCopy
              (ihl k m calls frame).operand.runs (fun _ _ ⟨ha, _⟩ => ⟨t, ha, sa⟩)
              (fun _ _ ⟨ha, grown⟩ _ => ⟨(ha.value sa).valueOf, grown⟩)
              fun _ s ⟨_, grown⟩ _ => ?_)
            exact (ihr k s calls (frame.overwrite grown (.inr (ctx.accepted calls)))).value.runs.weaken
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
      exact constructRuns found cons noInit arity fun _ _ mem => ih _ _ mem (steps.argument mem)⟩
  | initializer found cons init eligible _ arity typed places exclusive changeable ih =>
    exact ⟨fun value => absurd rfl (valueNot value _), fun S eq => by
      cases eq
      apply structRuns_of_call cons
      exact steps.initializer .here found cons init eligible
        ⟨arity, typed, fun _ _ mem notF => ih _ _ mem notF (steps.argument mem), places, exclusive, changeable⟩⟩
  | print free builtin _ arity typed scalar ih =>
    refine scalarOnly (by simp) fun {_} fuel m calls frame => ?_
    exact ScalarEvaluation.print free builtin arity
      (fun a t hm => (ih a t hm (steps.argument hm)).1 (by
        rcases scalar t (List.of_mem_zip hm).2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))) scalar calls frame

/-- The ordinary and initializer rules for mutable scalar roots
discharge the call steps of the same expression induction. -/
theorem evalTyped {prog : Program} {vars env e t} (typed : ScalarTyped prog vars e t) :
    TypedRuns prog vars env e t :=
  evalTypedAt typed {
    ordinary := fun {_ _ _} _ callee args {_} _ _ calls frame =>
      (evalCall_returns false callee args calls frame).weaken fun _ _ ⟨_, typed, writes⟩ => ⟨typed rfl, writes⟩
    initializer := fun {_ _ _ _} _ found _ => initializerRuns found
  }

/-- A well-typed expression of a value type gives a value of its type. -/
theorem evalScalarTyped {prog : Program} {vars env e t} (typed : ScalarTyped prog vars e t)
    (value : ValueTy t) : ScalarRuns prog vars env e t :=
  (evalTyped typed).1 value

end MojoGrimoire.Soundness
