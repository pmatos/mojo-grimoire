import MojoGrimoireProofs.Check.InitializerLifetime
import MojoGrimoireProofs.Check.KeepStmt
import MojoGrimoireProofs.Check.ListElementWrite
import MojoGrimoireProofs.Check.RefWrites

/-!
Assignment to a field of a variable, including an initializer's receiver. A direct field path
skips all subscript handling. The successful value check may record
changes, but leaves the receiver in place for the assignment to update.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup CallInput

/-- A value expression without an assignment target uses ordinary value
mode. Assignment may first need to supply a target for a getter. -/
theorem checkExpr_asValue (prog : Program) (e : Expr) :
    checkExpr prog e = checkExprAs prog false e := rfl

/-- Updating a complete variable at a field leaves a complete value,
still held at the root. The change to its record can affect the paths
of touched fields. The other records are unchanged. -/
theorem directField_records {prog : Program} {vars : List VarState} {v : VarState} {path : Path}
    (found : vars.find? (·.name == v.name) = some v) (full : v.uninit = []) :
    ∃ before after next, vars = before ++ v :: after ∧
      setVar.go (receiverAssigned prog v path) vars = before ++ next :: after ∧
      next.name = v.name ∧ next.ty = v.ty ∧ next.access = v.access ∧
      next.uninit = [] ∧ initialized next.held [] = false := by
  induction vars with
  | nil => simp at found
  | cons u rest ih =>
    by_cases same : u.name = v.name
    · have eq : u = v := by simpa [List.find?, same] using found
      subst u
      refine ⟨[], rest, receiverAssigned prog v path, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
      · simp [setVar.go, receiverAssigned]
      · simp [receiverAssigned, full, initPart]
      · simp only [receiverAssigned, initialized_uninitialize]; simp [initialized]
    · have tail : rest.find? (·.name == v.name) = some v := by
        simpa [List.find?, beq_eq_false_iff_ne.mpr same] using found
      obtain ⟨before, after, next, old, updated, facts⟩ := ih tail
      refine ⟨u :: before, after, next, by rw [old]; rfl, ?_, facts⟩
      rw [setVar.go]
      simp only [show (receiverAssigned prog v path).name = v.name from rfl,
        beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ite_false, updated, List.cons_append]

end MojoGrimoire.Check
