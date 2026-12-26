import MojoGrimoire.Parse.Expr

/-!
A type where brackets, a parenthesis or `&` that follow it are no part of it:
in a pattern, `Box[Int](x)`, and in the bound of a parameter,
`def() & Copyable`. Everywhere else what stands for a type may go on as an
expression (`MojoGrimoire.Parse.typeOrExpression`, #1596).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads a type and nothing that may follow it. -/
def plainType (n : Nat) : P Ty :=
  bareTy (expr n) (collectionArgument (arith n [addOps, mulOps])) (n + 1)

end MojoGrimoire.Parse
