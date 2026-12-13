import MojoGrimoire.Check.InitializerAssign
import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoGrimoire.Soundness.StructArgCheck

/-!
A write to a field of an initializer's receiver. The path gives the
expected type for the value and the part removed from the pending paths.
The receiver keeps its name, type and access.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The permission check and value type in an accepted assignment
to a direct field, with its exact update of the starting variable. -/
theorem checkedDirectField {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {receiver : VarState} {p : Place} {steps : List Step} {e : Expr} {u : Ty} {Q : Ty → Prop}
    (found : s.vars.find? (·.name == receiver.name) = some receiver)
    (plain : ∀ os m sub tmp, receiver.access ≠ .alias os m sub tmp)
    (target : fieldSteps p = some (receiver.name, steps))
    (field : ∀ x, p ≠ .var x) (typed : typeOfPath prog receiver.ty p = some u)
    (origins : Check.RefFacts.VarOrigins s.vars)
    (valueMode : checkExprAs prog false e false (some p) = checkExpr prog e)
    (noConv : ∀ actual, fnConverts actual u = false)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (checked : CheckReads (checkExpr prog e) s Q)
    (ok : (checkSimple prog fd (.assign p e)).run s = .ok ((), s')) :
    (requireMutable p).run s = .ok ((), s) ∧
    Q u ∧ s' = {s with vars := setVar.go (receiverAssigned prog receiver (splitPlace p).2) s.vars,
                       changes := s'.changes} := by
  obtain ⟨q, f, rfl⟩ : ∃ q f, p = .field q f := by
    cases p with
    | var x => exact (field x rfl).elim
    | field q f => exact ⟨q, f, rfl⟩
    | _ => simp [fieldSteps] at target
  obtain ⟨root, flat⟩ := splitPlace_fields target
  obtain ⟨shape, -⟩ := shapeOf_fields prog target
  have getter := throughGetter_fields prog target
  have indices : checkIndices prog (.field q f) = pure () := by
    rw [Check.checkIndices_eq, getter, pure_bind, indicesOf_fields prog _ target]
  have place : CheckReads (Check.placeTy prog (.field q f)) s (· = u) :=
    CheckReads.ofRun (fun c => placeTy_fields (s := {s with changes := c}) found _ _ u target typed) rfl
  exact Check.checkSimple_directField (by rw [root]; exact found) plain flat indices getter
    (placeTy_fields found _ _ u target typed) shape origins valueMode noList wrong
    (fun mid => ScalarAssign.assignmentValueReads place checked (fun t _ => noConv t) s.changes () mid) ok

/-- An accepted assignment to a field of `self` validates the right-hand
side at the field's type and updates the pending paths with `initPart`. -/
theorem checkedInitializerAssign {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {receiver : VarState} {p : Place} {steps : List Step} {e : Expr} {u : Ty} {Q : Ty → Prop}
    (found : s.vars.find? (·.name == "self") = some receiver)
    (out : receiver.access = .constructing) (target : fieldSteps p = some ("self", steps))
    (field : ∀ x, p ≠ .var x) (typed : typeOfPath prog receiver.ty p = some u)
    (origins : Check.RefFacts.VarOrigins s.vars)
    (valueMode : checkExprAs prog false e false (some p) = checkExpr prog e)
    (noConv : ∀ actual, fnConverts actual u = false)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (checked : CheckReads (checkExpr prog e) s Q)
    (ok : (checkSimple prog fd (.assign p e)).run s = .ok ((), s')) :
    Q u ∧ s' = {s with vars := setVar.go (receiverAssigned prog receiver (splitPlace p).2) s.vars,
                       changes := s'.changes} := by
  have name := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == "self") found)
  rw [← name] at target found
  exact (checkedDirectField found (by simp [out]) target field typed origins
    valueMode noConv noList wrong checked ok).2

end MojoGrimoire.Soundness
