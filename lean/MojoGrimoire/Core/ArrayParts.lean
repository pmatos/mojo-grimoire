import MojoGrimoire.Core.Syntax

/-!
The names of the calls that make an array of the elements of others (#2060).
-/

namespace MojoGrimoire.Core

/-- The name of a call of `repeat` that gives an array of `m` elements. -/
def repeatName (m : Nat) : Name := s!"repeat[{m}]"

/-- The number of elements of the array that the call named `m` gives, when it is
one of `repeat`. -/
def repeatLength? (m : Name) : Option Nat :=
  if m.startsWith "repeat[" then ((m.drop 7).dropEnd 1).toString.toNat? else none

end MojoGrimoire.Core
