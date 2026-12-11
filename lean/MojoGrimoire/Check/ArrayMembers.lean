import MojoGrimoire.Core.Program

/-!
The names that the members of an array take beyond its comparisons and
`copy` (#912): the name under which inference passes the length of the
array that `concat` takes to the signature
(`MojoGrimoire.Check.arrayMethod`), the name of an array's `unsafe_get`,
and the members that are outside the
subset until the types they use are modelled (`MojoGrimoire.Parse.typedOutsideSubset`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The name of a call of `concat` whose argument is an array of `j`
elements: `concat` itself when `j` is 0, or for an argument whose length
inference does not find, and otherwise `concat` marked with `j`. -/
def concatName (j : Nat) : Name :=
  if j == 0 then "concat" else s!"concat${j}"

/-- The name of a call of an array's `unsafe_get`, which gives a reference
into the array, where a call that stays a call of a list's gives a copy
of its element: an array and a list are one value when the program
runs. -/
def arrayGetName : Name := "unsafe_get$array"

/-- The length of the array that a call of the method named `m` passes
to `concat` (`concatName`), when `m` names `concat`. -/
def concatLength (m : Name) : Option Nat :=
  if m == "concat" then some 0
  else if m.startsWith "concat$" then ((m.drop 7).toString.toNat?).filter (· != 0)
  else none

/-- The members of an array that the compiler accepts and that are outside
the subset (#912, by the ruling of 2026-12-10 on #911): those whose types
the model does not have yet, a hasher, a writer, a pointer, an iterator, a
string, a closure or a parameter of a method; the initializers and the
destructor called by name; and the private methods and fields. -/
def arrayOutsideMembers : List Name :=
  ["__init__", "__deinit__", "deinit_with", "__getitem_param__", "__hash__", "unsafe_ptr",
   "write_to", "write_repr_to", "__iter__", "__reversed__", "repeat", "get_type_name",
   "_unchecked_get", "_compare", "_write_self_to", "_to_device_type",
   "_byte_size_favors_field_copy", "_is_convertible_to_device_type",
   "_is_implicitly_encodable_to", "_array", "_cabi_element_type", "_cabi_length",
   "_DeviceElementType"]

/-- Whether the element type `t` holds `None`, which does not conform to
`Equatable`: the compiler rejects an array's `__contains__` on such
elements as a violated constraint, which the model leaves unmodelled, as
for a struct element (#194). -/
def holdsNone : Ty → Bool
  | .noneType => true
  | .list u | .array u _ => holdsNone u
  | _ => false

end MojoGrimoire.Check
