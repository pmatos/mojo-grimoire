import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.ScalarPrintCheck
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarCheckState
import MojoGrimoireProofs.Soundness.ScalarCleanup
import MojoGrimoireProofs.Soundness.ScalarWeaker
import MojoGrimoireProofs.Check.StmtCases

/-!
Checking a `return` in a scalar body. Its value has the body's result
type, and a bare `return` is allowed only in a body whose result type is
`None`. Returning an owned variable moves its value out, which changes
only that variable's initialization; returning a reference reads the
value it points at and moves nothing. Nothing after the `return` is
reachable.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck ScalarCheck

/-- Replacing a variable by one of the same name, type and ownership keeps
the layout of the frame. -/
theorem setVar_layout {w v : VarState} {x : Name} : ∀ {vs : List VarState},
    vs.find? (·.name == x) = some v → scalarLayout w = scalarLayout v →
    (setVar.go w vs).map scalarLayout = vs.map scalarLayout
  | [], found, _ => by simp at found
  | u :: us, found, same => by
    have wname : w.name = v.name := congrArg Prod.fst same
    by_cases h : u.name = x
    · rw [List.find?_cons_of_pos (by simp [h])] at found
      cases found
      simp [setVar.go, wname, same]
    · rw [List.find?_cons_of_neg (by simp [h])] at found
      have vname : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      have differ : (u.name == w.name) = false := by simp [wname, vname, h]
      simp only [setVar.go, differ, Bool.false_eq_true, ite_false, List.map_cons]
      rw [setVar_layout found same]

end MojoGrimoire.Soundness
