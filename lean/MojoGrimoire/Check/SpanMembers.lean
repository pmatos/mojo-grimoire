import MojoGrimoire.Check.String

/-!
The members of `StringSpan` (#1820), each probed in
`tests/sweep/string-spans/bound.cases.json`: what one is when it is named
without a call, and which ones have no operation here.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The members of a view of a text that no operation here covers. -/
def unmodelledSpanMembers : List Name :=
  ["__add__", "as_imm", "bytes", "_check_valid_index", "_codepoint_byte_offset", "codepoint_slices",
   "codepoint_slices_reversed", "codepoints", "copy", "count_graphemes", "__fspath__",
   "grapheme_indices", "graphemes", "graphemes_reversed", "__hash__", "_interleave",
   "_justify",
   "_kgen_niched_field_name", "__merge_with__", "origin", "__radd__", "__reversed__", "split",
   "split_at_grapheme", "splitlines", "_strip", "to_python_object", "_unchecked_get_byte",
   "write_repr_to", "write_to"]

/-- The members of a view that are values and not methods. -/
def spanValueMembers : List Name := ["_kgen_niched_field_name", "origin"]

/-- The methods of a view that have several declarations. -/
def overloadedSpanMembers : List Name :=
  ["__eq__", "__getitem__", "__init__", "split"]

/-- Whether a view of a text has the operation of the method `m`: all but
those that change the text, and the copy, which is another view. -/
def onView (m : Name) : Bool :=
  match StringOp.ofMethod m with
  | none | some .append | some .copy => false
  | _ => true

/-- Whether a view of a text has the member `m`. -/
def spanHasMember (m : Name) : Bool :=
  onView m || m == "__iter__" || m == "unsafe_ptr" || (textWriterBase m).isSome || unmodelledSpanMembers.contains m || overloadedSpanMembers.contains m

/-- The error of the member `m` of a view of a text, named without a call:
a reference to an overloaded declaration is `ambiguousCall`, and any other
method is a closure, `unsupportedBoundMethod` (`bs_*`). -/
def boundSpanMember (m : Name) : CheckError :=
  if !spanHasMember m then .unknownAttribute "StringSpan" m
  else if overloadedSpanMembers.contains m then .ambiguousCall m
  else .unsupportedBoundMethod m

/-- Whether a use of the member `m` of a view of a text, called when `call`,
is outside the subset. -/
def spanMemberOutside (call : Bool) (m : Name) : Bool :=
  unmodelledSpanMembers.contains m && (call || spanValueMembers.contains m)

end MojoGrimoire.Check
