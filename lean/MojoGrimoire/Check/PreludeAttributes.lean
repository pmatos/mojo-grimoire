import MojoGrimoire.Check.Errors
import MojoGrimoire.Check.PreludeNames

/-!
The error of a name that nothing declares.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error of a lookup of the name `x`, which nothing in scope has:
`unknownVariable`, but for `None`, which has no attributes, and for an
overloaded function of the prelude, which is no value. -/
def unknownName (x : Name) : CheckError :=
  if x == "None" then .unknownAttribute x ""
  else if preludeOverloaded.contains x then .ambiguousCall x else .unknownVariable x

end MojoGrimoire.Check
