import MojoGrimoire.Check.MemberNames

/-!
The methods of the library's generic types that take parameters of their own (#1599), such as
the place of the receiver in `Dict[Int, Int].keys` or the type of the hasher in `__hash__`.
Such a method can be named and discarded, but no variable keeps it, since its type
lacks those parameters.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The methods of the generic type `g` of the library that take parameters of their own. -/
def parametricMethods (g : Name) : List Name :=
  ["__getitem_param__", "__hash__", "__reversed__", "_write_self_to", "deinit_with", "write_repr_to", "write_to"] ++
  match g with
  | "Array" =>
    ["__getitem__", "_is_convertible_to_device_type", "_is_implicitly_encodable_to", "_to_device_type",
     "_unchecked_get", "concat", "ptr", "repeat", "uninitialized", "unsafe_get", "unsafe_ptr"]
  | "Counter" => ["items", "keys", "values"]
  | "Deque" => ["__getitem__", "_unchecked_get"]
  | "Dict" => ["__getitem__", "fromkeys", "items", "keep_if", "keys", "values"]
  | "List" =>
    ["_niched_field", "_storage_ptr", "_unsafe_next_uninit_ptr", "index", "try_index", "unsafe_get", "unsafe_ptr",
     "write_niche"]
  | "Optional" =>
    ["__getitem__", "_is_convertible_to_device_type", "_is_implicitly_encodable_to", "_to_device_type",
     "_unsafe_element_ptr", "_unsafe_get_enum_payload", "_unsafe_unchecked_value", "_write_to", "and_then", "map",
     "unsafe_value", "value"]
  | "Tuple" => ["__contains__", "concat"]
  | "Variant" =>
    ["_unsafe_ptr", "is_type_supported", "isa", "replace", "set", "unsafe_get", "unsafe_replace", "unsafe_unwrap",
     "unwrap"]
  | _ => []

end MojoGrimoire.Check
