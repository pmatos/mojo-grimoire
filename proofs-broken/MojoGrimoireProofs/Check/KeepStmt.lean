import MojoGrimoireProofs.Check.KeepExpr
import MojoGrimoireProofs.Check.StmtCases

/-!
A step keeps a variable steady when it keeps the variable's record and
the names of all the variables. A step that keeps every record keeps each
variable steady. Setting a record, marking a move and transferring a
place keep steady every variable but the one they change, and the checks
of what may end, of a constructed value and of the elements of a literal
read the state. The simple statements of
`MojoGrimoire.Check.KeepSimple` are built from these.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 use
this module through the statement induction of
`MojoGrimoire.Check.KeepBlock`.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem requireTransferable_readonly (prog : Program) (p : Place) : ReadOnly (requireTransferable prog p) := by
  unfold requireTransferable
  keep_steps

theorem transferPlace_steady (prog : Program) {x : Name} {q : Place} (other : (splitPlace q).1 ≠ x) :
    Steady x (transferPlace prog q) := by
  unfold transferPlace
  keep_steps
  all_goals exact markMoved_steady prog other

theorem checkEnd_readonly (prog : Program) (v : VarState) : ReadOnly (checkEnd prog v) := by
  unfold checkEnd
  keep_steps

theorem checkExit_readonly (prog : Program) : ReadOnly (checkExit prog) := by
  unfold checkExit flowCheck flowCheckAt
  keep_steps

set_option maxHeartbeats 1000000 in
theorem checkConstructed_readonly (prog : Program) (p : Place) (e : Expr) :
    ReadOnly (checkConstructed prog p e) := by
  unfold checkConstructed
  keep_steps

theorem misfitFirst_preserves {view : Type} {observe : State → view} (e : Expr) (fit : Fit) (t : Ty)
    {check : Bool → CheckM Ty} (checked : ∀ r, Preserves observe (check r)) :
    Preserves observe (misfitFirst e fit t check) := by
  unfold misfitFirst resultCopyLast
  keep_steps

end MojoGrimoire.Check.Untouched
