import MojoGrimoireProofs.Soundness.FieldExclusive
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Soundness.ScalarOrder

/-!
Direct arguments drawn from struct parameters, including the parameter
itself and copied scalar fields. Use the same argument checking induction
as ordinary calls. A borrow and a scalar load may start at the very same
field. Only the borrow arrives as a place at binding time.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The parameter takes a struct or scalar by reference, or reads a
scalar by value. Register-passable structs by value are excluded. -/
def FieldParam (prog : Program) (prm : Param) : Prop :=
  (StructBorrow true prm ∧ passedByValue prog prm = false) ∨
    prm.conv = .read ∧ (prm.ty = .int ∨ prm.ty = .bool)

/-- Field parameters have one of the two borrowing conventions, even
when a scalar is copied for a read. -/
theorem FieldParam.mode {prog prm} (param : FieldParam prog prm) :
    prm.conv = .read ∨ prm.conv = .mutable := by
  rcases param with ⟨kind, _⟩ | ⟨read, _⟩
  · exact kind.imp And.left And.right
  · exact .inl read

/-- No direct field argument supplies an output parameter. -/
theorem FieldParam.noOut {prog prm} (param : FieldParam prog prm) : prm.conv ≠ .out := by
  rcases param.mode with h | h <;> simp [h]

/-- A declared chain of fields from a direct struct variable. The
chain may be empty. A borrowed scalar parameter can itself be
forwarded again, including one bound to a field. -/
inductive FieldSource (prog : Program) (vars : List VarState) : Expr → VarState → Ty → Prop where
  | place {p : Place} {v : VarState} {steps : List Step} {t : Ty}
      (path : fieldSteps p = some (v.name, steps))
      (found : vars.find? (·.name == v.name) = some v)
      (access : ScalarAccess v.access)
      (source : (∃ S, v.ty = .struct S) ∨ v.access ≠ .owned ∧ (v.ty = .int ∨ v.ty = .bool))
      (typed : typeOfPath prog v.ty p = some t) : FieldSource prog vars (.place p) v t

/-- Checking an argument supplies its parameter type and, for a mutable
borrow, permission to write through its root. -/
def CheckedFieldArg (prog : Program) (vars : List VarState) (a : Expr) (prm : Param) : Prop :=
  FieldParam prog prm ∧ ∃ v, FieldSource prog vars a v prm.ty ∧
    (prm.conv = .mutable → v.access.canChange = true)

variable {prog : Program} {s : Check.State} {env : Env} {m : Machine} {building : Bool}
    {a : Expr} {prm : Param}

end MojoGrimoire.Soundness
