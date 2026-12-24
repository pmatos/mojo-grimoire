import MojoGrimoireProofs.Check.KeepProbes

/-!
The probes of an operator read the state and leave it whole: the fits and
conversions of a comparison's literals, the misfit and the parameter of
its right operand found from the operands' forms, whether an operand is
read by reference, and what the test of a left operand lacks.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

macro_rules | `(tactic| keep_leaf) => `(tactic|
  with_reducible exact (literalFits_readonly _ (operandTy_readonly _) _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (operandFit_readonly _ _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (operandMisfit_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (byRef_readonly _ _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (rightParamOf_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (boolLhsMisfit_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (boolRhsMisfit_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (readsSelf_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (heldLeft_readonly _ _ _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (leftLacks_readonly _ _ _).observed)

end MojoGrimoire.Check.Untouched
