import MojoGrimoire.Check.Errors
import MojoGrimoire.Check.PreludeNames

/-!
The attributes of the type `List` of the standard library's prelude, and the
error of a field of it that the program may not read or assign (#1039).

`List.a` is a field of the name `List` when the program declares no variable,
struct or function of that name. A variable of the root `missingAttrRoot`
stands for it, which no declaration is, so that the error is reported where
and when the lookup of the name `List` would be.

The lists come from every identifier of the 1.3 nightly's library and
executables, 108,019 of them, probed as `_ = List.NAME`, and each attribute
found so probed as the target of `=` and `+=`. On the 1.4 nightly, about
60,000 identifiers of both nightlies were probed again as `_ = List.NAME`:
the three trivial-ness flags and `_KgenNichedFieldName` were renamed, the
last to `_kgen_niched_field_name` (#1399).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The attributes of `List` that an assignment may not change: it is
"expression must be mutable in assignment", `immutablePlace`. -/
def listImmutableMembers : List Name :=
  ["_InteriorOrigin", "__add__", "__bool__", "__contains__",
   "__deinit__", "__eq__", "__getitem__", "__hash__", "__iadd__", "__imul__", "__init__",
   "__iter__", "__len__", "__mul__", "__ne__", "__reversed__",
   "__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable",
   "__unsafe_is_trivially_movable", "_annotate_delete", "_annotate_increase",
   "_annotate_new", "_annotate_shrink", "_dangling_storage", "_dealloc_storage",
   "_grow_amortized", "_kgen_niched_field_name", "_niched_field", "_realloc", "_storage_ptr",
   "_unchecked_grow",
   "_unsafe_assume_destroyed_and_deallocate", "_unsafe_next_uninit_ptr", "_write_self_to",
   "append", "byte_length", "capacity", "classify_niche", "clear", "copy", "count",
   "deinit_with", "extend", "index", "insert", "niche_count", "pop", "reserve", "resize",
   "reverse", "shrink", "swap_elements", "try_index", "unsafe_get", "unsafe_ptr",
   "unsafe_set", "unsafe_take_allocation", "write_niche", "write_repr_to", "write_to"]

/-- The attributes of `List` that need the type of its elements. -/
def listOpenMembers : List Name := ["IteratorOwnedType", "IteratorType", "T"]

/-- The fields of a `List`, which only a value has. -/
def listFields : List Name := ["_len", "_storage"]

/-- Every attribute of `List`: `listImmutableMembers` and those whose
assignment the compiler rejects otherwise. Any other name is missing:
`'List[_]' value has no attribute`, `unknownAttribute`. -/
def listAttributes : List Name :=
  listImmutableMembers ++ listOpenMembers ++ listFields ++ ["_NichedField", "_PointerType"]

/-- The root that stands for the type `n` in its field `a`: no name of a
program holds `&`. It marks a field that is missing and a member that is
assigned to alike. -/
def missingAttrRoot (n a : Name) : Name := "&" ++ n ++ "." ++ a

/-- The type and the attribute that the root `x` stands for, if it is one of
`missingAttrRoot`. -/
def missingAttrOf (x : Name) : Option (Name × Name) :=
  match x.toList with
  | '&' :: rest =>
    let n := rest.takeWhile (· != '.')
    some (String.ofList n, String.ofList (rest.drop (n.length + 1)))
  | _ => none

/-- The error of a lookup of the name `x`, which nothing in scope has:
`unknownVariable`, but for `None`, which has no attributes, and for an
overloaded function of the prelude, which is no value, and unless `x` stands
for an attribute of a type (`missingAttrOf`). Then it is `immutablePlace` for a member of `List`, which
only an assignment names, `arityMismatch` for one that needs the type of the elements,
`unknownVariable` for a field, which only a value has, and `unknownAttribute` for a missing one. -/
def unknownName (x : Name) : CheckError :=
  match missingAttrOf x with
  | none => if x == "None" then .unknownAttribute x ""
    else if preludeOverloaded.contains x then .ambiguousCall x else .unknownVariable x
  | some (n, a) =>
    if n == "List" && listImmutableMembers.contains a then .immutablePlace (.field (.var n) a)
    else if n == "List" && listOpenMembers.contains a then .arityMismatch n 1 0
    else if n == "List" && listFields.contains a then .unknownVariable a
    else .unknownAttribute n a

end MojoGrimoire.Check
