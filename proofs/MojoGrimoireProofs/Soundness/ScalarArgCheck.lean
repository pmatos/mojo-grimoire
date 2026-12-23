import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarCheckOperand
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.ScalarMutCheck
import MojoGrimoireProofs.Soundness.StructArgCheck

/-!
Validating one argument of a call to a function with scalar and struct
parameters, in a program of the fragment. A scalar argument of a `read`
or `var` parameter is passed by value; one of a `mut` parameter must be a
variable, or a reference into a whole variable, whose cell is passed. A construction passed to a `read` struct parameter is located
nowhere. Checking an argument reads the state, and types it at its
parameter's type. A place is read once every argument is checked, and so
is checked again then, which only reads the state.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- How many changes the state records reads it. -/
theorem markReads (s : Check.State) : CheckReads mark s (fun _ => True) :=
  CheckReads.bind (CheckReads.get s) (fun _ _ => CheckReads.pure _ trivial)

/-- Checking a variable by reference is reading its place. -/
theorem scalarCheckVariableRead (prog : Program) (x : Name) :
    checkExprAs prog true (.place (.var x)) = readPlace prog (.var x) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- Checking a variable by value is copying its place. -/
theorem scalarCheckVariableCopy (prog : Program) (x : Name) :
    checkExprAs prog false (.place (.var x)) = copyPlace prog (.var x) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- The only late location of an argument is the place it is. -/
def scalarPlaces : Expr → List Place
  | .place p => [p]
  | _ => []

/-- An argument of the fragment is no literal read late. -/
theorem scalarLiteralLocs {prog : Program} {P : List (Name × Ty)} {e : Expr} (he : opArg prog P e = true) :
    literalLocs prog e = pure [] := by
  cases e <;> first | rfl | simp [opArg, opExpr] at he

end ScalarCheck

end MojoGrimoire.Soundness
