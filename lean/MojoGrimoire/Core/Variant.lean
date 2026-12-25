import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Pattern
import MojoGrimoire.Core.Tuple

/-!
The types of values that are of one of several types (#2059).

`Variant[A, B]` holds a value of the type `A` or one of the type `B`. It is a
struct with one hidden list for each of its types, of which one has an
element, the value, and the others none. So what a `Variant` holds is a
place, `v[A]`, as an element of a list is, and dies with it.
-/

namespace MojoGrimoire.Core

/-- The field of a variant that holds its value when that has the type number
`k`. -/
def variantField (k : Nat) : Name := heldPrefix ++ toString k

/-- Whether `s` names a type of variants. -/
def isVariantName (s : Name) : Bool := genericOf? s == some "Variant"

/-- The methods of a variant that take types in brackets, with the start of
the name of the method for one type or for one list of types. -/
def variantMethods : List (Name × Name) :=
  [("isa", "$isa"), ("unwrap", "$take"), ("unsafe_unwrap", "$take"), ("replace", "$replace"),
    ("unsafe_replace", "$replace"), ("set", "$set"), ("unsafe_get", "$at"),
    ("deinit_with", "$deinitWith"), ("is_type_supported", "$supported")]

/-- The name of the method that `m` stands for, called for the types with the
numbers `ks` (`variantMethods`). -/
def variantMethod (m : Name) (ks : List Nat) : Name :=
  (variantMethods.lookup m).getD m ++ "_".intercalate (ks.map toString)

/-- The call in the text of the library that fails when it is instantiated: a
variant was asked for a type that it does not have. -/
def typeMissing : Name := "$typeMissing"

/-- The names of the parameters in brackets of the method `m` of a variant. -/
def variantParameters (m : Name) : List Name :=
  if m.endsWith "replace" then ["Tin", "Tout"] else ["T"]

/-- Whether `m` is a method of variants, with or without its types in
brackets. -/
def isVariantMethod (m : Name) : Bool :=
  (variantMethods.lookup (m.takeWhile (· != '[')).toString).isSome

/-- The place and the name of a method that `e` names without a call: `p.m`, and for a
variant also with its type in brackets, `v.isa[Int]`. -/
def methodName? (e : Expr) : Option (Place × Name) :=
  match e with
  | .place (.field p m) => some (p, m)
  | .place (.index (.field p m) _) => if isVariantMethod m then some (p, m) else none
  | _ => none

/-- What `NoneType()` gives: a value of its own, where `None` is a literal
(#2059). -/
def newNone : Place := .deref "$refNone" (.call noneCall [])

end MojoGrimoire.Core
