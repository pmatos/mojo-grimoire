import MojoGrimoireProofs.Check.ListPassing
import MojoGrimoireProofs.Soundness.ScalarCheckOperand
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Soundness.ScalarOrder

/-!
Borrowing list variables in a call. A successful argument check gives
the list's declared type and, in reachable flow, its initialization.
A mutable borrow also requires permission to change the variable.
For calls on list variables these facts suffice through evaluation,
loading and binding, even for repeated and forwarded borrows.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A list variable borrowed at the parameter's type. The caller's layout
rules out a reference alias. Only reachable flow proves initialization. -/
inductive CheckedListArg (s : Check.State) : Expr → Param → Prop where
  | root {v : VarState} {x name : Name} {c : Conv} {u : Ty}
      (borrow : c = .read ∨ c = .mutable) (elem : u = .int ∨ u = .bool)
      (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
      (ty : v.ty = .list u) (init : Strict s → initialized v.uninit [] = true) :
      CheckedListArg s (.place (.var x)) ⟨c, name, .list u⟩

/-- A checked list variable contributes a whole-list location to the
exclusivity check of the call. -/
theorem CheckedListArg.borrow {s : Check.State} {a : Expr} {prm : Param}
    (h : CheckedListArg s a prm) : ∃ x, a = .place (.var x) ∧ ListBorrow s.vars x (a, prm) := by
  cases h with
  | root mode _ found access ty _ => exact ⟨_, rfl, .root found ty access.notAlias mode⟩

/-- If two arguments borrow the same caller cell, both are reads.
The call rules out repeating a mutable variable. Different variables
at that root must both be read-only in the caller's frame. -/
theorem ScalarFrame.rootBorrow_reads {prog store vars env building} {v w : VarState}
    {a b : Conv} {i j : Nat} (frame : ScalarFrame prog store vars env building)
    (hv : v ∈ vars) (hw : w ∈ vars)
    (left : env.lookup v.name = some (varBinding i v)) (right : env.lookup w.name = some (varBinding j w))
    (first : a = .read ∨ v.access.canChange = true) (second : b = .read ∨ w.access.canChange = true)
    (repeated : v.name = w.name → a = .read ∧ b = .read) (same : i = j) :
    a = .read ∧ b = .read := by
  by_cases eq : v.name = w.name
  · exact repeated eq
  have reads := frame.apart v hv w hw eq _ _ left right rfl rfl ⟨same, .inl List.nil_prefix⟩
  exact ⟨first.resolve_right (fun change => canChange_readOnly change reads.1),
    second.resolve_right (fun change => canChange_readOnly change reads.2)⟩

end MojoGrimoire.Soundness
