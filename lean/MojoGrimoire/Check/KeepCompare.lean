import MojoGrimoire.Check.KeepProbes

/-!
The probes of an operator read the state and leave it whole: the fits and
conversions of a comparison's literals, the misfit and the parameter of
its right operand found from the operands' forms, whether an operand is
read by reference, and what the test of a left operand lacks.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 use
this module through the statement induction of
`MojoGrimoire.Check.KeepBlock`.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

mutual
theorem literalFits_readonly (leafTy : Expr → CheckM (Option Ty)) (probe : ∀ e, ReadOnly (leafTy e))
    (left : Bool) : (t : Ty) → (e : Expr) → ReadOnly (literalFits leafTy left t e)
  | t, .list .unknown es => by
    simp only [literalFits]
    split
    · split
      · exact elemsFit_readonly leafTy probe left _ es
      · exact Preserves.pure _
    · exact elemsFit_readonly leafTy probe left _ es
    · split
      · exact Preserves.pure _
      · exact elemsFit_readonly leafTy probe left _ es
    · exact Preserves.pure _
    · exact Preserves.pure _
  | t, .list (.list _) _ | t, .list (.array ..) _ | t, .list .int _ | t, .list .bool _
  | t, .list .str _ | t, .list .noneType _ | t, .list (.struct _) _ => by
    simp only [literalFits]; exact Preserves.pure _
  | t, .int _ | t, .bool _ | t, .str _ | t, .place _ | t, .transfer _ | t, .copy _ | t, .call ..
  | t, .method .. | t, .unary .. | t, .binary .. | t, .listInit .. | t, .withDrops ..
  | t, .temp .. => by
    simp only [literalFits]; exact (probe _).bind fun _ => Preserves.pure _

theorem elemsFit_readonly (leafTy : Expr → CheckM (Option Ty)) (probe : ∀ e, ReadOnly (leafTy e))
    (left : Bool) : (u : Ty) → (es : List Expr) → ReadOnly (elemsFit leafTy left u es)
  | _, [] => by simp only [elemsFit]; exact Preserves.pure _
  | u, e :: es => by
    simp only [elemsFit]
    exact (literalFits_readonly leafTy probe left u e).bind fun _ =>
      (elemsFit_readonly leafTy probe left u es).bind fun _ => Preserves.pure _
end

theorem operandFit_readonly (prog : Program) (op : BinOp) (e : Expr) (t : Option Ty) (left : Bool) :
    ReadOnly (operandFit prog op e t left) := by
  unfold operandFit
  keep_steps
  all_goals first | exact operandTy_readonly prog _| exact literalFits_readonly _ (operandTy_readonly prog) _ _ _| exact keepsBefore_readonly prog _ _ _| exact beforeMisfit_readonly prog _ _ _

theorem heldCopy_readonly (prog : Program) (e : Expr) : ReadOnly (heldCopy prog e) := by
  unfold heldCopy
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _| exact keepsBefore_readonly prog _ _ _| exact beforeMisfit_readonly prog _ _ _

theorem keepsBefore_readonly (prog : Program) (op : BinOp) (a b : Expr) :
    ReadOnly (keepsBefore prog op a b) := by
  unfold keepsBefore
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _| exact lackingTy_readonly prog _ (operandTy_readonly prog) _| exact beforeByRef_readonly prog _ _ _

theorem lackingTy_candidate_readonly (prog : Program) (formTy : Expr → CheckM (Option Ty))
    (probe : ∀ e, ReadOnly (formTy e)) : (e : Expr) → ReadOnly (lackingTy.candidate prog formTy e)
  | .binary op a b => by
    have ha := lackingTy_candidate_readonly prog formTy probe a
    have hb := lackingTy_candidate_readonly prog formTy probe b
    simp only [lackingTy.candidate]
    keep_steps
    all_goals first | exact ha | exact hb | exact probe _
  | .withDrops e .. => by
    simp only [lackingTy.candidate]; exact lackingTy_candidate_readonly prog formTy probe e
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .call .. | .method .. | .unary ..
  | .list .. | .listInit .. | .temp .. => by
    simp only [lackingTy.candidate]
    keep_steps
    all_goals exact probe _

theorem lackingTy_readonly (prog : Program) (formTy : Expr → CheckM (Option Ty))
    (probe : ∀ e, ReadOnly (formTy e)) (e : Expr) : ReadOnly (lackingTy prog formTy e) := by
  unfold lackingTy
  keep_steps
  all_goals first | exact lackingTy_candidate_readonly prog formTy probe e | exact probe _

theorem beforeMisfit_readonly (prog : Program) (op : BinOp) (a b : Expr) :
    ReadOnly (Before.operandMisfit prog op a b) := by
  unfold Before.operandMisfit
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _| exact beforeByRef_readonly prog _ _ _

theorem operandMisfit_readonly (prog : Program) (op : BinOp) (a b : Expr) :
    ReadOnly (operandMisfit prog op a b) := by
  unfold operandMisfit
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _ | exact beforeMisfit_readonly prog _ _ _

theorem beforeByRef_readonly (prog : Program) (op : BinOp) (e other : Expr) :
    ReadOnly (Before.byRef prog op e other) := by
  unfold Before.byRef
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _ | exact beforeMisfit_readonly prog _ _ _

theorem byRef_readonly (prog : Program) (op : BinOp) (e other : Expr) (left : Bool) :
    ReadOnly (byRef prog op e other left) := by
  unfold byRef
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _ | exact beforeMisfit_readonly prog _ _ _ | exact beforeByRef_readonly prog _ _ _

theorem rightParamOf_readonly (prog : Program) (op : BinOp) (a b : Expr) :
    ReadOnly (rightParamOf prog op a b) := by
  unfold rightParamOf
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _ | exact beforeMisfit_readonly prog _ _ _ | exact beforeByRef_readonly prog _ _ _

theorem boolRhsMisfit_readonly (prog : Program) (op : BinOp) (a b : Expr) :
    ReadOnly (boolRhsMisfit prog op a b) := by
  unfold boolRhsMisfit
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _ | exact beforeMisfit_readonly prog _ _ _ | exact beforeByRef_readonly prog _ _ _

theorem readsSelf_readonly (prog : Program) (op : BinOp) (a : Expr) : ReadOnly (readsSelf prog op a) := by
  unfold readsSelf
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _ | exact beforeMisfit_readonly prog _ _ _ | exact beforeByRef_readonly prog _ _ _

theorem heldLeft_readonly (prog : Program) (op : BinOp) (a b : Expr) (typeA typeB : CheckM Ty) :
    ReadOnly (heldLeft prog op a b typeA typeB) := by
  unfold heldLeft conversionConstraint convertedConstraint
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _ | exact beforeMisfit_readonly prog _ _ _ | exact beforeByRef_readonly prog _ _ _

theorem typedSimdLeft_readonly (prog : Program) (op : BinOp) (a b : Expr) :
    ReadOnly (typedSimdLeft prog op a b) := by
  unfold typedSimdLeft
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _ | exact beforeMisfit_readonly prog _ _ _ | exact beforeByRef_readonly prog _ _ _

theorem leftLacks_readonly (prog : Program) (op : BinOp) (a : Expr) : ReadOnly (leftLacks prog op a) := by
  unfold leftLacks
  keep_steps
  all_goals first | exact operandTy_readonly prog _ | exact operandFit_readonly prog _ _ _ _ | exact literalFits_readonly _ (operandTy_readonly prog) _ _ _ | exact heldCopy_readonly prog _ | exact keepsBefore_readonly prog _ _ _ | exact lackingTy_readonly prog _ (operandTy_readonly prog) _ | exact beforeMisfit_readonly prog _ _ _ | exact beforeByRef_readonly prog _ _ _

macro_rules | `(tactic| keep_leaf) => `(tactic|
  with_reducible exact (literalFits_readonly _ (operandTy_readonly _) _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (operandFit_readonly _ _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (operandMisfit_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (byRef_readonly _ _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (rightParamOf_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (boolRhsMisfit_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (readsSelf_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (heldLeft_readonly _ _ _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (typedSimdLeft_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (leftLacks_readonly _ _ _).observed)

end MojoGrimoire.Check.Untouched
