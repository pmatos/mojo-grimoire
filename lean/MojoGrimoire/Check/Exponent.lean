import MojoGrimoire.Check.MethodSignature

/-!
The exponent of `p **= e` on a number or a vector (#1596). The operator
`**` takes an exponent of each kind of number, but its in-place method
`__ipow__` takes an `Int` alone. An exponent of any other type is a mismatch
of types. A float literal, which has no type of its own yet, builds an `Int`
instead, and the constraint of that constructor does not hold.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The callee that takes the exponent of an in-place power, which no name of
a program can be: it gives back the `Int` that it takes. -/
def exponentCall : Name := "$exponent"

/-- The signature of `exponentCall`. -/
def exponentSig (f : Name) : Option Signature :=
  if f == exponentCall then some ⟨none, [⟨.read, "rhs", .int⟩], .int, none, false⟩ else none

end MojoGrimoire.Check
