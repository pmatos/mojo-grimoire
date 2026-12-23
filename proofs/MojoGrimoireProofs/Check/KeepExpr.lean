import MojoGrimoireProofs.Check.KeepSteps

/-!
Checking a plain expression keeps every variable record, whatever the
state and the program: as a value or by reference, as an argument, as an
index and as the operand whose type a comparison reads. So does checking
the indices of a plain place, and plain arguments.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on these facts once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply checkIndices_vars)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply finishCall_vars)

/-- What checking a place keeps. -/
structure PlaceKept (prog : Program) (p : Place) : Prop where
  typed : SameVars (typePlace prog p)
  indexed : ∀ typed, SameVars (indicesOf prog typed p)

/-- What checking an expression keeps, in each of its uses. -/
structure ExprKept (prog : Program) (e : Expr) : Prop where
  checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef e late target arg)
  passed : ∀ fit callee prm load, SameVars (checkArg prog fit callee prm load e)
  typed : SameVars (typeArg prog e)
  index : ∀ base, SameVars (checkIndex prog base e)
  indexed : ∀ p, e = .place p → ∀ typed, SameVars (indicesOf prog typed p)

/-- What checking arguments keeps. -/
structure ArgsKept (prog : Program) (es : List Expr) : Prop where
  typed : SameVars (typeArgs prog es)
  checked : ∀ fit callee load ps n m, SameVars (checkArgs prog fit callee load ps es n m)
  printed : SameVars (printArgs prog es)
  each : ∀ e ∈ es, ExprKept prog e

end MojoGrimoire.Check.Untouched
