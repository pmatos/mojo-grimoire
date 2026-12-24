import MojoGrimoireProofs.Check.KeepCompare

/-!
The steps of a call and of an operation that keep every variable record:
the checks of a place passed to a parameter, the reads of operands once
every operand is evaluated, the changes a call records, the locations it
passes and the events it records. Most of them read the state; the
others record changes, invalidate references or record instantiation
events.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem requireMutable_readonly (p : Place) (fit : Fit) : ReadOnly (requireMutable p fit) := by
  unfold requireMutable
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (requireMutable_readonly _ _).observed)
theorem requireInPlace_readonly (f : Name) (args : List Expr) : ReadOnly (requireInPlace f args) := by
  unfold requireInPlace
  keep_steps

theorem refResult_readonly (prog : Program) (asRef : Bool) (sig : Signature) (args : List Expr) :
    ReadOnly (refResult prog asRef sig args) := by
  unfold refResult
  keep_steps
  all_goals
    unfold flowThrow flowThrowAt flowCheckAt
    keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (requireInPlace_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (reject_called_state _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (resolve_callee_state _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (refResult_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (passIntElem_readonly _ _ _ _).observed)
/-- A probe that may type a method's receiver sets back the state it started from. -/
theorem returnsRef_readonly (prog : Program) (e : Expr) : ReadOnly (returnsRef prog e) := by
  unfold returnsRef
  split
  · keep_steps
  · intro s out a run
    obtain ⟨s0, mid, got, tail⟩ := bind_success run
    cases got
    obtain ⟨_, mid', _, tail⟩ := bind_success tail
    obtain ⟨_, mid'', set, last⟩ := bind_success tail
    cases set
    cases last
    rfl
  · keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (type_first_state _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (returnsRef_readonly _ _).observed)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (tempOrigin_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (lateLocs_readonly _ _).observed)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (nestedLocs_readonly _ _).observed)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact elemLocs_readonly _ _)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (literalLocs_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckLocs_readonly _ _).observed)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckPlaces_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckLiterals_readonly _ _ _).observed)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckArgs_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckIntElemArgs_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (locationArgs_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (changedArgs_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (throughGetter_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (copiedValue_readonly _ _).observed)
theorem copyPlace_readonly (prog : Program) (p : Place) : ReadOnly (copyPlace prog p) := by
  unfold copyPlace
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact copyPlace_readonly _ _)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (passPlace_readonly _ _ _ _ _ _).observed)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact recordChange_vars _ _ _)

theorem subscript_vars (prog : Program) (p : Place) (k : Nat) : SameVars (subscript prog p k) := by
  unfold subscript
  keep_steps

theorem instThrow_vars (err : CheckError) : SameVars (instThrow err) := by
  unfold instThrow instCheck
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact changePlace_vars _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact subscript_vars _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact instRecord_vars _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact instThrow_vars _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact instCall_vars _ _)

end MojoGrimoire.Check.Untouched
