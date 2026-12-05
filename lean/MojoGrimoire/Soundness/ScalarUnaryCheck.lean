import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Soundness.ScalarCheckOperand

/-! Extracting the scalar operand types from the executable checker. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads ScalarCheck

/-- In a frame of owned scalars, every successful check of a variable
derives its type, and records that its value is initialized where the
checker validates ownership. -/
theorem scalarVariableReads {prog : Program} {s : Check.State} {x : Name} (asRef : Bool)
    (mode : ScalarMode s)
    (locals : ∀ v ∈ s.vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool)) :
    CheckReads (checkExprAs prog asRef (.place (.var x))) s
      (ScalarTypedAs (Strict s) s.vars (.place (.var x))) := by
  intro t s' check
  cases found : s.vars.find? (·.name == x) with
  | none => rw [unknownVariable found] at check; contradiction
  | some v =>
    obtain ⟨owned, scalar⟩ := locals v (List.mem_of_find?_eq_some found)
    obtain ⟨rfl, state, initialized⟩ := checkedVariableAs mode found owned scalar check
    exact ⟨state, .var found scalar initialized⟩

theorem ScalarCheck.unaryTyOfMethod {prog : Program} {op : UnOp} {a : Expr} {ta t : Ty}
    (ok : methodUnaryTy prog op a ta = .ok t) : unaryTy op ta = .ok t := by
  unfold methodUnaryTy at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · exact ok

/-- On success, the full unary checker has checked its operand and applied
the built-in typing rule. Both the operand precheck and folded-test check
may reject before the final result. -/
theorem scalarUnaryReads {prog : Program} {s : Check.State} {op : UnOp} {a : Expr}
    (asRef : Bool) (scalar : scalarExpr a = true)
    (arg : CheckReads (checkExprAs prog (op != .neg) a) s (ScalarTypedAs (Strict s) s.vars a)) :
    CheckReads (checkExprAs prog asRef (.unary op a)) s (ScalarTypedAs (Strict s) s.vars (.unary op a)) := by
  rw [checkExprAs]
  apply CheckReads.bind (operandTyReads scalar)
  intro form _
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  apply CheckReads.bind arg
  intro ta typed
  have result : CheckReads (Check.lift (methodUnaryTy prog op a ta)) s
      (ScalarTypedAs (Strict s) s.vars (.unary op a)) :=
    (CheckReads.lift s _).weaken fun _ h => .unary typed (unaryTyOfMethod h)
  dsimp only
  split
  · exact CheckReads.bind (CheckReads.rejectFolded _) (fun _ _ => result)
  · exact result

end MojoGrimoire.Soundness
