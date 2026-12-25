import MojoGrimoire.Check.MemberNames

/-!
The members of the collections of the standard library that a file must import,
of dictionaries and of variants, and what each is, found as those of
`MojoGrimoire.Check.MemberNames` are: `_ = x.m` and `T.m` were probed for 1,896
names (#1770, #2059, #2060, #2061).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The constants that each of these types has. -/
def flagNames : List Name :=
  ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable"]

/-- The members of the generic type `g`, if it is one of these. -/
def collectionMembers? (g : Name) : Option Members :=
  match g with
  | "Variant" => some {
      methods :=
        ["__deinit__", "__eq__", "__getitem_param__", "__hash__", "__ne__", "_unsafe_ptr", "copy",
         "deinit_with", "is_type_supported", "isa", "replace", "set", "unsafe_get", "unsafe_replace",
         "unsafe_unwrap", "unwrap", "write_repr_to", "write_to"]
      overloaded :=
        ["__init__"]
      constants := flagNames
      types :=
        ["Ts", "_InteriorOrigin"]
      fields :=
        ["_storage"] }
  | "Dict" => some {
      methods :=
        ["__bool__", "__contains__", "__deinit__", "__eq__", "__getitem__", "__hash__", "__ior__", "__iter__",
         "__len__", "__ne__", "__or__", "__reversed__", "__setitem__", "_insert", "clear", "copy",
         "deinit_with", "find", "fromkeys", "hasher", "insert", "items", "keep_if", "keys", "pop", "popitem",
         "setdefault", "take_items", "update", "values", "write_repr_to", "write_to"]
      overloaded :=
        ["__init__", "get"]
      constants := flagNames
      types :=
        ["IteratorOwnedType", "IteratorType", "K", "S", "V"] }
  | "Set" => some {
      methods :=
        ["__and__", "__bool__", "__contains__", "__deinit__", "__eq__", "__ge__", "__gt__", "__hash__",
         "__iand__", "__ior__", "__isub__", "__iter__", "__ixor__", "__le__", "__len__", "__lt__", "__ne__",
         "__or__", "__sub__", "__xor__", "_write_self_to", "add", "clear", "copy", "deinit_with", "difference",
         "difference_update", "discard", "insert", "intersection", "intersection_update", "isdisjoint",
         "issubset", "issuperset", "pop", "remove", "symmetric_difference", "symmetric_difference_update",
         "union", "update", "write_repr_to", "write_to"]
      overloaded :=
        ["__init__"]
      constants := flagNames
      types :=
        ["IteratorOwnedType", "IteratorType", "S", "T"]
      fields :=
        ["_data"] }
  | "Counter" => some {
      methods :=
        ["__add__", "__and__", "__bool__", "__contains__", "__deinit__", "__eq__", "__getitem__", "__iadd__",
         "__iand__", "__ior__", "__isub__", "__iter__", "__len__", "__ne__", "__neg__", "__or__", "__pos__",
         "__setitem__", "__sub__", "clear", "copy", "elements", "fromkeys", "ge", "gt", "items", "keys", "le",
         "lt", "most_common", "popitem", "subtract", "total", "update", "values", "write_repr_to", "write_to"]
      overloaded :=
        ["__init__", "get", "pop"]
      constants := flagNames
      types :=
        ["IteratorOwnedType", "IteratorType", "S", "V"]
      fields :=
        ["_data"] }
  | "Deque" => some {
      methods :=
        ["__add__", "__bool__", "__contains__", "__deinit__", "__eq__", "__getitem__", "__hash__", "__iadd__",
         "__imul__", "__iter__", "__len__", "__mul__", "__ne__", "__reversed__", "_realloc", "_unchecked_get",
         "_unsafe_assume_destroyed_and_deallocate", "_write_self_to", "append", "appendleft", "clear", "copy",
         "count", "deinit_with", "extend", "extendleft", "index", "insert", "peek", "peekleft", "pop",
         "popleft", "remove", "reverse", "rotate", "write_repr_to", "write_to"]
      overloaded :=
        ["__init__"]
      constants := ["default_capacity"] ++ flagNames
      types :=
        ["ElementType", "IteratorOwnedType", "IteratorType"]
      fields :=
        ["_data"] }
  | "LinkedList" => some {
      methods :=
        ["__bool__", "__contains__", "__deinit__", "__eq__", "__hash__", "__iter__", "__len__", "__ne__",
         "__reversed__", "_write_self_to", "append", "clear", "copy", "count", "deinit_with", "extend",
         "get_nth", "index", "insert", "maybe_pop", "pop", "prepend", "reverse", "write_repr_to", "write_to"]
      overloaded :=
        ["__init__"]
      constants := flagNames
      types :=
        ["ElementType", "IteratorOwnedType", "IteratorType"] }
  | "BinaryHeap" => some {
      methods :=
        ["__deinit__", "__len__", "clear", "copy", "peek", "pop", "push"]
      overloaded :=
        ["__init__"]
      constants := flagNames
      types :=
        ["T"]
      fields :=
        ["_data"] }
  | "BitSet" => some {
      methods :=
        ["__bool__", "__deinit__", "__len__", "clear", "clear_all", "copy", "difference", "intersection", "set",
         "set_all", "test", "test_range", "toggle", "toggle_all", "union", "write_repr_to", "write_to"]
      overloaded :=
        ["__init__"]
      constants := ["size"] ++ flagNames }
  | "StaticTuple" => some {
      methods :=
        ["__deinit__", "__eq__", "__ge__", "__getitem__", "__gt__", "__le__", "__len__", "__lt__", "__ne__",
         "__setitem__", "_is_convertible_to_device_type", "_is_implicitly_encodable_to", "_to_device_type",
         "copy", "get", "get_type_name", "write_repr_to", "write_to"]
      overloaded :=
        ["__init__"]
      constants := ["size"] ++ flagNames
      types :=
        ["T", "_DeviceElementType", "_mlir_type", "device_type", "element_type"]
      fields :=
        ["_mlir_value"] }
  | "IndexList" => some {
      methods :=
        ["__add__", "__deinit__", "__eq__", "__floordiv__", "__ge__", "__getitem__", "__gt__", "__hash__",
         "__le__", "__len__", "__lt__", "__mul__", "__ne__", "__rfloordiv__", "__setitem__", "__sub__",
         "_is_convertible_to_device_type", "_is_implicitly_encodable_to", "_to_device_type", "as_tuple", "cast",
         "copy", "flattened_length", "get", "get_row_major_strides", "get_type_name", "reverse",
         "write_repr_to", "write_to"]
      overloaded :=
        ["__init__"]
      constants := ["element_type", "size"] ++ flagNames
      types :=
        ["device_type"]
      fields :=
        ["data"] }
  | "StringDict" => some {
      methods :=
        ["__contains__", "__deinit__", "__iter__", "__len__", "__setitem__", "_insert", "copy", "deinit_with",
         "find", "insert", "items", "keys", "pop", "popitem", "values", "write_repr_to", "write_to"]
      overloaded :=
        ["__getitem__", "__init__"]
      constants := flagNames
      types :=
        ["IteratorType", "V"]
      fields :=
        ["_dict"] }
  | "DictEntry" => some {
      methods :=
        ["__deinit__", "copy", "deinit_with", "reap_key", "reap_value"]
      overloaded :=
        ["__init__"]
      constants := flagNames
      types :=
        ["K", "V"]
      fields :=
        ["key", "value"] }
  | _ => none

end MojoGrimoire.Check
