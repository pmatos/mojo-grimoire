import MojoGrimoireProofs.Soundness.DirectAssignCheck
import MojoGrimoireProofs.Soundness.InitializerFrame
import MojoGrimoireProofs.Soundness.ListStore
import MojoGrimoireProofs.Soundness.StructReadCheck

/-!
A mutable parameter may change value in an initializer. Its validation
record stays the same, as does every pending path of the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck

/-- An assignment to a mutable parameter checks the value at its
declared type and preserves the parameter's entry record. -/
theorem checkedParamAssignment {prog : Program} {fd : FunDecl} {s mid : Check.State}
    {p : Param} {e : Expr} {P : Ty → Prop}
    (found : s.vars.find? (·.name == p.name) = some (paramState p)) (mutableParam : p.conv = .mutable)
    (noView : isView p.ty = false) (origins : RefFacts.VarOrigins s.vars)
    (mode : checkExprAs prog false e false (some (.var p.name)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none) (fixed : ∀ t, P t → fixedTy t = true)
    (checks : CheckReads (checkExpr prog e) (booked s ⟨s.slotted, s.slotFrom, standingLiteral e, s.owed⟩) P)
    (step : (checkSimple prog fd (.assign (.var p.name) e)).run s = .ok ((), mid)) :
    P p.ty ∧ mid = {s with changes := mid.changes} := by
  have views : ∀ u k, p.ty ≠ .listIter u (.view k) := by
    intro u k eq
    rw [eq] at noView
    cases noView
  have access := paramState_mutable mutableParam views
  obtain ⟨-, post, -, update, -⟩ := assignedDirect (p := .var p.name) (steps := []) (u := (paramState p).ty) found
    (by simp [access]) (by simp [access]) (by rw [paramState_ty]; exact noView) rfl rfl origins
    mode noList wrong fixed checks step
  have same : receiverAssigned prog (paramState p) [] = paramState p := by
    have form : paramState p = ⟨p.name, p.ty, .mutable, [], [], [[]], [], []⟩ := by
      simp only [paramState, mutableParam, paramState_held views]
    rw [form]
    rfl
  change mid = {s with vars := setVar.go (receiverAssigned prog (paramState p) []) s.vars, changes := mid.changes} at update
  rw [same, setVar_found_self (v := paramState p) (by rw [paramState_name]; exact found)] at update
  exact ⟨paramState_ty p ▸ post, update⟩

/-- An accepted assignment to a mutable parameter establishes the
property of the expression at the parameter type and preserves the receiver frame. -/
theorem checkedInitializerParam {prog : Program} {fd : FunDecl} {s mid : Check.State}
    {name : Name} {ps : List Param} {v : VarState} {p : Param} {e : Expr} {P : Ty → Prop}
    (frame : ReceiverFrame name ps s v) (mem : p ∈ ps) (mutableParam : p.conv = .mutable)
    (noView : isView p.ty = false)
    (mode : checkExprAs prog false e false (some (.var p.name)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none) (fixed : ∀ t, P t → fixedTy t = true)
    (checks : CheckReads (checkExpr prog e) (booked s ⟨s.slotted, s.slotFrom, standingLiteral e, s.owed⟩) P)
    (step : (checkSimple prog fd (.assign (.var p.name) e)).run s = .ok ((), mid)) :
    P p.ty ∧ mid = {s with changes := mid.changes} ∧ ReceiverFrame name ps mid v := by
  obtain ⟨post, update⟩ := checkedParamAssignment (frame.param mem) mutableParam noView frame.origins
    mode noList wrong fixed checks step
  exact ⟨post, update, by rw [update]; exact frame.reset _⟩

end MojoGrimoire.Soundness
