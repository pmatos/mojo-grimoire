import MojoGrimoireProofs.Check.KeepReads
import MojoGrimoireProofs.Check.KeepBranches

/-!
The tests of a struct operand of `and` and `or`, and the type of a binary
operation once both operands are checked, keep every variable record. A
same-type test passes the left operand again from the state the check of
that operand left, then sets back the state it started from.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem checkedBinaryTy_vars (prog : Program) (op : BinOp) (a b : Expr) (ta tb : Ty) (ka kb : Nat) :
    SameVars (checkedBinaryTy prog op a b ta tb ka kb) := by
  unfold checkedBinaryTy
  keep_steps

end MojoGrimoire.Check.Untouched
