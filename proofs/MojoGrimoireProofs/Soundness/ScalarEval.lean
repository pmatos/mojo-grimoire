import MojoGrimoireProofs.Soundness.ListIndex
import MojoGrimoireProofs.Soundness.ScalarPrintValue
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.RefRead
import MojoGrimoireProofs.Soundness.ScalarSteps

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
    (e : Expr) : Prop where
  ordinary : ∀ {f fd args}, CallSite f args e → ScalarCallee prog f fd → ArgsRunAt prog ctx vars env fd args →
    CallRunsAt prog ctx vars env f args (Returns fd.result)
  initializer : ∀ {S sd fd args}, CallSite S args e → Check.Declares prog S sd → constructs prog S = true →
    sd.init = some fd → initializerEligible prog sd fd = true →
    ArgsRunAt prog ctx vars env {fd with params := fd.params.tail} args →
    CallRunsAt prog ctx vars env S args (fun r => ∃ v, r = .value v ∧ WholeValue prog (.struct S) v)

/-- The same call rules apply to every subexpression. -/
theorem CallSteps.below {prog ctx vars env e a} (steps : CallSteps prog ctx vars env e)
    (sub : ∀ {f args}, CallSite f args a → CallSite f args e) : CallSteps prog ctx vars env a where
  ordinary site := steps.ordinary (sub site)
  initializer site := steps.initializer (sub site)

/-- Restricting call rules to an argument uses its membership in the
argument list, even when the argument is paired with a parameter. -/
theorem CallSteps.argument {prog ctx vars env g es a} (steps : CallSteps prog ctx vars env (.call g es))
    {α : Type} {ps : List α} {p : α} (mem : (a, p) ∈ es.zip ps) : CallSteps prog ctx vars env a :=
  steps.below (.arg (List.of_mem_zip mem).1)

/-- All the evaluation forms of a well-typed expression preserve its type
at any depth and fuel admitted by the call rules. A scalar expression
gives a value of its type, and a construction a whole value of its
struct. Both respect the field permissions of the frame. -/
theorem evalTypedAt {prog : Program} {ctx : EvalContext prog} {vars env e t} (typed : ScalarTyped prog vars e t)
    (steps : CallSteps prog ctx vars env e) :
    TypedRunsAt prog ctx vars env e t := by
  have scalarOnly {e t} (ty : ∀ S, t ≠ .struct S) (h : ScalarRunsAt prog ctx vars env e t) :
      TypedRunsAt prog ctx vars env e t := ⟨fun _ => h, fun S eq => absurd eq (ty S)⟩
  have valueNot {t} (value : ValueTy t) : ∀ S, t ≠ .struct S := fun S h => by
    rcases value with v | v | v <;> rw [v] at h <;> cases h
  induction typed with
  | int n =>
    exact scalarOnly (by simp) <| ofValue (e := .int n) (fun _ => ⟨rfl, rfl⟩) fun {_} fuel m _ _ =>
      Gives.exec ⟨_, (ScalarValue.intLit n).valueOf, fun _ _ => readInt ..⟩
  | bool b =>
    exact scalarOnly (by simp) <| ofValue (e := .bool b) (fun _ => ⟨rfl, rfl⟩) fun {_} fuel m _ _ =>
      Gives.exec ⟨_, (ScalarValue.bool b).valueOf, fun _ _ => readBool ..⟩
  | @var x v found access scalar init =>
    refine scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h])) ?_
    intro building fuel m calls frame
    obtain ⟨_, _, _, ⟨_, lookup⟩, slot, read, hw⟩ := frame.lookupScalar found access scalar (init trivial)
    exact readRefVar lookup (.var lookup) lookup slot read hw prog fuel
  | refVar found access scalar init =>
    exact scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h]))
      (refVarRuns found access scalar (init trivial))
  | elem found access list scalar init _ ih =>
    exact scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h]))
      (elemRuns found access list (init trivial) ((ih (steps.below .index)).1 (.inl rfl)))
  | call callee _ result arity typed places exclusive changeable ih =>
    refine scalarOnly (valueNot result) (ScalarEvaluation.call callee.free ?_)
    exact steps.ordinary .here callee
      ⟨arity, typed, fun _ _ mem notF => ih _ _ mem notF (steps.argument mem), places, exclusive, changeable⟩
  | len free builtin _ _ ih =>
    exact scalarOnly (by simp) fun {_} fuel m calls frame => ScalarEvaluation.len free builtin lenOf_int
      fun j lt => evalListArg_int j ((ih (steps.below (.arg (.head _)))).1 (.inl rfl)) (ctx.mono calls (Nat.le_of_lt lt)) frame
  | lenList free builtin _ found access list init =>
    refine scalarOnly (by simp) ?_
    intro building fuel m calls frame
    obtain ⟨_, es, cap, -, -, read⟩ := lenArg_list (prog := prog) frame found access list (init trivial)
    exact ScalarEvaluation.len (P := (· = .list es cap)) free builtin (lenOf_list es cap)
      fun j _ => Gives.exec ⟨_, rfl, read j⟩
  | @unary op a ta t arg notCons plain checked ih =>
    have value := arg.valueTy notCons
    have scalar := unaryTy_scalar value checked
    have ih : ScalarRunsAt prog ctx vars env a ta := (ih (steps.below .unary)).1 value
    refine scalarOnly (valueNot (by rcases unaryTy_result plain scalar checked with h | h <;> simp [ValueTy, h])) ?_
    apply ofValue (e := .unary op a) (fun _ => ⟨rfl, rfl⟩)
    intro building fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n => exact unaryStep ih scalar plain checked n m calls frame
  | @binary op a b ta tb t left right lc rc notMat checked ihl ihr =>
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
          notMat checked n m calls frame
  | @short op a b t left' lc decided _ ih =>
    have value := left'.valueTy lc
    have ih : ScalarRunsAt prog ctx vars env a t := (ih (steps.below .left)).1 value
    obtain ⟨isOr, known, x, literal, truth⟩ : ∃ isOr, op = (if isOr then .or else .and) ∧
        ∃ x, flowLiteral a = some x ∧ x.truth = isOr := by
      unfold shortCircuit at decided
      split at decided
      · rename_i x literal
        split at decided
        · exact ⟨true, eq_of_beq decided, x, literal, ‹_›⟩
        · exact ⟨false, eq_of_beq decided, x, literal, Bool.eq_false_iff.mpr ‹¬ _›⟩
      · cases decided
    refine scalarOnly (valueNot value) ?_
    apply ofValue (e := .binary op a b) (fun _ => by subst known; cases isOr <;> exact ⟨rfl, rfl⟩)
    intro building fuel m calls frame
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have run : Executes (evalLogic prog n env isOr a b [] []) m
          (fun w store => ValueOf t w ∧ OverwritesAt ctx.fields env m.store store) := by
        cases n with
        | zero => exact Executes.out _ _
        | succ k =>
          have ready := ctx.mono calls (Nat.le_of_lt (by omega : k < k + 1 + 1))
          have left := (literalRuns (prog := prog) (env := env) m a x literal k).2.2.also (ih k m ready frame).operand
          refine RunsAs.executes (logicOrder (copiedTest_typed left') left
            (fun _ _ ⟨eq, _, held, _⟩ => ⟨t, held, literalOf_type (eq ▸ held)⟩)
            (fun _ _ ⟨eq, _, held, grown⟩ _ => ⟨(held.value (literalOf_type (eq ▸ held))).valueOf, grown⟩)
            fun _ _ ⟨eq, _, _, _⟩ other => ?_)
          rw [eq] at other
          simp only [operandValue, literalOf_truth, truth, Option.some.injEq] at other
          exact absurd other (by cases isOr <;> simp)
      subst known
      cases isOr <;> exact run.nested 1
  | field found root param _ typed scalar =>
    exact scalarOnly (valueNot (by rcases scalar with h | h <;> simp [ValueTy, h]))
      (fieldRuns found root ⟨param.1.imp_right fun r => ⟨r.1, r.2 trivial⟩, param.2⟩ typed scalar)
  | construct found cons noInit _ arity typed ih =>
    exact ⟨fun value => absurd rfl (valueNot value _), fun S eq => by
      cases eq
      exact constructRuns found cons noInit arity
        (fun _ mem => let ⟨_, pair⟩ := zip_partner arity mem; (typed _ _ pair).uncopied) fun _ _ mem => ih _ _ mem (steps.argument mem)⟩
  | initializer found cons init eligible _ arity typed places exclusive changeable ih =>
    exact ⟨fun value => absurd rfl (valueNot value _), fun S eq => by
      cases eq
      apply structRuns_of_call cons
      exact steps.initializer .here found cons init eligible
        ⟨arity, typed, fun _ _ mem notF => ih _ _ mem notF (steps.argument mem), places, exclusive, changeable⟩⟩
  | print free builtin _ arity typed scalar ih =>
    refine scalarOnly (by simp) fun {_} fuel m calls frame => ?_
    exact ScalarEvaluation.print free builtin (firstArg_typed arity typed)
      (tempsList_fills fun a mem => have ⟨t, among⟩ := zip_partner arity.symm mem; (typed a t among).fills) arity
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
    initializer := fun {_ _ _ _} _ found cons => initializerRuns (constructs_ordinary cons) found
  }

/-- A well-typed expression of a value type gives a value of its type. -/
theorem evalScalarTyped {prog : Program} {vars env e t} (typed : ScalarTyped prog vars e t)
    (value : ValueTy t) : ScalarRuns prog vars env e t :=
  (evalTyped typed).1 value

end MojoGrimoire.Soundness
