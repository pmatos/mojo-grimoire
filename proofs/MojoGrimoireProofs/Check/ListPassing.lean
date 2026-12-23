import MojoGrimoireProofs.Check.FieldPassing

/-!
The exclusivity premise for binding borrowed list arguments in step 4
of #36. The call frame needs to know that two arguments borrowing the
same list variable can only be two reads. This includes passing an
element mutably (D-0017), even across unrelated arguments and in either
order. A copied scalar element is no borrow. These facts concern the
locations of a call, independently of the evaluation of its arguments.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup RootCleanup

/-- A direct list variable passed by reference, or one of its elements
passed mutably. The variable is not an alias bound with `ref`. -/
inductive ListBorrow (vars : List VarState) (x : Name) : Expr × Param → Prop where
  | root {v : VarState} {u : Ty} {n : Name} {c : Conv}
      (found : vars.find? (·.name == x) = some v) (list : v.ty = .list u)
      (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
      (mode : c = .read ∨ c = .mutable) :
      ListBorrow vars x (.place (.var x), ⟨c, n, .list u⟩)
  | element {v : VarState} {u : Ty} {n : Name} {i : Expr}
      (found : vars.find? (·.name == x) = some v) (list : v.ty = .list u)
      (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp) :
      ListBorrow vars x (.place (.index (.var x) i), ⟨.mutable, n, u⟩)

end MojoGrimoire.Check
