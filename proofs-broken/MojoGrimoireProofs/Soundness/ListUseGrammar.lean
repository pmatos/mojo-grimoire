import MojoGrimoireProofs.Soundness.ListFragment

/-!
The list names of a function determine where its shared operand grammar
can use list locals. A list name can be the base of an element read or
an argument of the standard library's `len`. An element can be read by
an argument of a call but cannot be passed to a `mut` parameter. A
reference of the function, bound with `ref`, may be read as an operand
and passed to a `mut` parameter, as a variable may.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- A scalar expression that avoids naming list locals except in the
library's `len` uses them within the shared operand grammar. -/
theorem opListUses_of_scalar {prog : Program} {L : List Name} : ∀ (e : Expr),
    scalarExpr e = true → avoids prog L e = true → opListUses prog L [] e = true
  | .int _, _, _ | .bool _, _, _ => rfl
  | .place (.var _), _, avoid => by simpa [opListUses, avoids] using avoid
  | .call f args, scalar, avoid => by
    simp only [avoids, Bool.or_eq_true] at avoid
    simp only [opListUses, Bool.or_eq_true]
    rcases avoid with len | elems
    · exact .inl len
    · simp [opNoElemMut_scalar (scalarCall_args scalar), opListUsesArgs_of_scalar args (scalarCall_args scalar) elems]
  | .unary op a, scalar, avoid =>
    opListUses_of_scalar a (by simpa [scalarExpr] using scalar) (by simpa [avoids] using avoid)
  | .binary op a b, scalar, avoid => by
    simp only [scalarExpr, avoids, Bool.and_eq_true] at scalar avoid
    simp [opListUses, opListUses_of_scalar a scalar.1 avoid.1, opListUses_of_scalar b scalar.2 avoid.2]
  | .str _, scalar, _ | .place (.field ..), scalar, _ | .place (.index ..), scalar, _
  | .place (.transferred _), scalar, _ | .transfer _, scalar, _ | .copy _, scalar, _ | .method .., scalar, _
  | .list .., scalar, _ | .listInit .., scalar, _ | .withDrops .., scalar, _ | .temp .., scalar, _ => by
    simp [scalarExpr] at scalar

/-- Arguments of the scalar grammar that avoid list locals also use them
within the shared operand grammar. -/
theorem opListUsesArgs_of_scalar {prog : Program} {L : List Name} : ∀ (args : List Expr),
    scalarArgs args = true → avoidsList prog L args = true → opListUsesArgs prog L [] args = true
  | [], _, _ => rfl
  | a :: args, scalar, avoid => by
    simp only [scalarArgs, avoidsList, Bool.and_eq_true] at scalar avoid
    simp [opListUsesArgs, opListUses_of_scalar a scalar.1 avoid.1, opListUsesArgs_of_scalar args scalar.2 avoid.2]
end

end MojoGrimoire.Soundness
