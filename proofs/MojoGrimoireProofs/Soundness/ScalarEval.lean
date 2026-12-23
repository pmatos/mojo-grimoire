import MojoGrimoireProofs.Soundness.ListIndex
import MojoGrimoireProofs.Soundness.ScalarPrintValue
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructEval
import MojoGrimoireProofs.Soundness.RefPlaces
import MojoGrimoireProofs.Soundness.ScalarArgs
import MojoGrimoireProofs.Soundness.ScalarStore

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

end MojoGrimoire.Soundness
