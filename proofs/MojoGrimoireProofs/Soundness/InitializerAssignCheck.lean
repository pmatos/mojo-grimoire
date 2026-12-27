import MojoGrimoireProofs.Soundness.DirectAssignCheck

/-!
A write to a field of a variable, such as an initializer's receiver. The
path gives the expected type for the value and the part removed from the
pending paths. The variable keeps its name, type and access.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open ScalarCheck

/-- The value type in an accepted assignment to a field of a struct
variable, with its exact update of the variable. -/
theorem checkedDirectField {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {receiver : VarState} {S : Name} {p : Place} {steps : List Step} {e : Expr} {u : Ty} {Q : Ty → Prop}
    (found : s.vars.find? (·.name == receiver.name) = some receiver) (struct : receiver.ty = .struct S)
    (plain : ∀ os ss m tmp, receiver.access ≠ .alias os ss m tmp)
    (single : ∀ os, receiver.access ≠ .iteratorArray os)
    (target : fieldSteps p = some (receiver.name, steps)) (typed : pathTy prog receiver.ty p = some u)
    (origins : Check.RefFacts.VarOrigins s.vars)
    (valueMode : checkExprAs prog false e false (some p) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none) (fixed : ∀ t, Q t → fixedTy t = true)
    (checked : CheckReads (checkExpr prog e) (booked s ⟨s.slotted, s.slotFrom, standingLiteral e, s.owed⟩) Q)
    (ok : (checkSimple prog fd (.assign p e)).run s = .ok ((), s')) :
    receiver.access.canChange = true ∧
    Q u ∧ DeclaredPath prog receiver.ty (splitPlace p).2 ∧
    s' = {s with vars := setVar.go (receiverAssigned prog receiver (splitPlace p).2) s.vars, changes := s'.changes} := by
  obtain ⟨change, post, read, updated, -⟩ := assignedDirect found plain single (by rw [struct]; rfl) target typed origins
    valueMode noList wrong fixed checked ok
  exact ⟨change, post, read, updated⟩

end MojoGrimoire.Soundness
