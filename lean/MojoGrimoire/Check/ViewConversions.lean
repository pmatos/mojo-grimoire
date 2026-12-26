import MojoGrimoire.Check.SignatureForm
import MojoGrimoire.Core.TextView
import MojoGrimoire.Check.PointerMethods

/-!
What a view costs that is passed to an overloaded function which takes one (#1225),
and the error of a value that is no such view or pointer.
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

/-- The error of a value of the type `actual` where a variable, a place or a
result of the type `expected` takes it: a pointer that only reads is made by an
initializer whose claim about the two origins nothing shows to hold (#1822). A text for C has none. -/
def misfitPointer (expected actual : Ty) : CheckError :=
  if pointerMismatch actual expected || isForeignText expected then .typeMismatch expected actual
  else .unprovenConstraint "__init__"

/-- The error of the value `e` of the type `actual` where the type `expected` is wanted
(`misfitPointer`). A list becomes a view by an initializer, which a view of the same
elements with another origin does not fit either (#1225). -/
def misfitOf (e : Expr) (expected actual : Ty) : CheckError :=
  match e, expected, actual with
  | .method _ m [], .listIter t (.held ..), .listIter u (.held ..) =>
    if m == viewMade && t == u then .unprovenConstraint "__init__" else misfitPointer expected actual
  | _, _, _ => misfitPointer expected actual

/-- What a call binds for the view of the type `t`: its origin and, if the type
leaves it open, whether the view may change what it shows. A `StringSpan` leaves
that open too. -/
def viewBindings (t : Ty) : Nat :=
  if isTextSpan t then 2 else match t with
  | .listIter _ (.view .inferred) => 2
  | .listIter _ (.view _) => 1
  | _ => 0

end MojoGrimoire.Check
