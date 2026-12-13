import MojoGrimoire.Check.InitializerParam
import MojoGrimoire.Soundness.InitializerFrame
import MojoGrimoire.Soundness.ListStore
import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoGrimoire.Soundness.StructReadCheck

/-!
A mutable parameter may change value in an initializer. Its validation
record stays the same, as does every pending path of the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- An assignment to a mutable parameter checks the value at its
declared type and preserves the parameter's entry record. -/
theorem checkedParamAssignment {prog : Program} {fd : FunDecl} {s mid : Check.State}
    {p : Param} {e : Expr} {P : Ty → Prop}
    (found : s.vars.find? (·.name == p.name) = some (paramState p)) (mutableParam : p.conv = .mutable)
    (origins : RefFacts.VarOrigins s.vars)
    (mode : checkExprAs prog false e false (some (.var p.name)) = checkExpr prog e)
    (noConv : ∀ actual, fnConverts actual p.ty = false)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (checks : CheckReads (checkExpr prog e) s P)
    (step : (checkSimple prog fd (.assign (.var p.name) e)).run s = .ok ((), mid)) :
    P p.ty ∧ mid = {s with changes := mid.changes} := by
  have target : CheckReads (placeTy prog (.var p.name)) s (· = p.ty) :=
    CheckReads.ofRun (fun c => placeTy_found (s := {s with changes := c}) found) (paramState_ty p)
  obtain ⟨post, update⟩ := checkSimple_mutableParam found mutableParam origins mode noList wrong
    (fun next => ScalarAssign.assignmentValueReads target checks (fun t _ => noConv t) s.changes () next) step
  rw [setVar_found_self (v := paramState p) (by rw [paramState_name]; exact found)] at update
  exact ⟨post, update⟩

/-- An accepted assignment to a mutable parameter establishes the
property of the expression at the parameter type and preserves the receiver frame. -/
theorem checkedInitializerParam {prog : Program} {fd : FunDecl} {s mid : Check.State}
    {name : Name} {ps : List Param} {v : VarState} {p : Param} {e : Expr} {P : Ty → Prop}
    (frame : ReceiverFrame name ps s v) (mem : p ∈ ps) (mutableParam : p.conv = .mutable)
    (mode : checkExprAs prog false e false (some (.var p.name)) = checkExpr prog e)
    (noConv : ∀ actual, fnConverts actual p.ty = false)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (checks : CheckReads (checkExpr prog e) s P)
    (step : (checkSimple prog fd (.assign (.var p.name) e)).run s = .ok ((), mid)) :
    P p.ty ∧ ReceiverFrame name ps mid v := by
  obtain ⟨post, update⟩ := checkedParamAssignment (frame.param mem) mutableParam frame.origins
    mode noConv noList wrong checks step
  rw [update]
  exact ⟨post, frame.vars, frame.named, frame.typed, frame.out, frame.strict, frame.ending, frame.unique, frame.quiet⟩

end MojoGrimoire.Soundness
