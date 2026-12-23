import MojoGrimoireProofs.Check.KeepVars

/-!
The probes that decide how an operand is checked read the state and leave
it whole, for every expression: its type from its form, its locations,
whether a reference it gives may point into a temporary, whether a call
reads it late, and the fits and conversions of a comparison.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem findVar_readonly (x : Name) : ReadOnly (findVar x) := by
  unfold findVar
  exact Preserves.get.bind fun _ => Preserves.pure _

theorem placeMutable_readonly (p : Place) : ReadOnly (placeMutable p) :=
  Preserves.get.bind fun _ => Preserves.pure _

theorem passedMutable_readonly (p : Place) : ReadOnly (passedMutable p) :=
  (placeMutable_readonly p).bind fun _ => Preserves.pure _

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (deadValue_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (deadCall_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (readonly_lookup _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (findVar_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (type_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (intElemBool_preserves _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (throughTemp_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (read_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (requireUnchanged_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (readonly_expect _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (readonly_implicit _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (passed_state _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (shapes_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (shape_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (subscripts_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (possibleLocation_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (locsOf_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (locOf_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (lateCall_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (operandTy_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (invalidated_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (placeMutable_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (passedMutable_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (use_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (noOwn_readonly _).observed)

end MojoGrimoire.Check.Untouched
