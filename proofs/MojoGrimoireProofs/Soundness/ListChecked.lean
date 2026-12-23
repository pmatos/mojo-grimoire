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

end MojoGrimoire.Soundness
