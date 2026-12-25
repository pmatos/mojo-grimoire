import MojoGrimoire.Check.SignatureForm
import MojoGrimoire.Core.TextView

/-!
What a view costs that is passed to an overloaded function which takes one (#1225).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What the conversion of a view of the type `t` into the type `u` counts, when both
are views of the same elements, and `changes`, which says whether the first may change
them, is known. A type that leaves open whether the view may change its elements takes
any for free, and so does one that says what the view does. A view that may change them
becomes an `ImmSpan` at `cost`, as any value converts, and one that may not
becomes no `MutSpan`. -/
def viewConversions? (cost : Nat) (changes : Option Bool) (t u : Ty) : Option (Option Nat) :=
  match changes, t, u with
  | some changes, .listIter v _, .listIter w (.view access) =>
    if v != w || isTextSpan t then none else some (match access, changes with
      | .reading, true => some cost
      | .changing, false => none
      | _, _ => some 0)
  | _, _, _ => none

end MojoGrimoire.Check
