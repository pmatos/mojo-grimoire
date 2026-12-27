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
  ["__add__", "as_imm", "_check_valid_index", "_codepoint_byte_offset", "copy", "count_graphemes", "__fspath__",
   "grapheme_indices", "__hash__", "_interleave",
   "_justify",
   "_kgen_niched_field_name", "__merge_with__", "origin", "__radd__", "__reversed__",
   "split_at_grapheme", "_strip", "to_python_object", "_unchecked_get_byte",
   "write_repr_to", "write_to"]

/-- The members of a view that are values and not methods. -/
def spanValueMembers : List Name := ["_kgen_niched_field_name", "origin"]

/-- The methods of a view that have several declarations. -/
def overloadedSpanMembers : List Name :=
  ["__eq__", "__getitem__", "__init__", "split"]

/-- Whether a view of a text has the operation of the method `m`: all but
those that change the text, and the copy, which is another view. -/
def onView (m : Name) : Bool :=
  m == "split" || (textWriterBase m).isSome || match StringOp.ofMethod m with
  | none | some .append | some .copy | some (.change _) => false
  | _ => true

/-- Whether a view of a text has the member `m`. -/
def spanHasMember (m : Name) : Bool :=
  onView m || m == "__iter__" || m == "__len__" || givesParts m || m == "unsafe_ptr" || (textWriterBase m).isSome || unmodelledSpanMembers.contains m || overloadedSpanMembers.contains m

/-- The error of the member `m` of a view of a text, named without a call:
a reference to an overloaded declaration is `ambiguousCall`, and any other
method is a closure, `unsupportedBoundMethod` (`bs_*`). The `__len__` of a text cannot be used in any way. -/
def boundSpanMember (m : Name) : CheckError :=
  if !spanHasMember m then .unknownAttribute "StringSpan" m
  else if m == "__len__" then .ambiguousStringLength
  else if overloadedSpanMembers.contains m then .ambiguousCall m
  else .unsupportedBoundMethod m

/-- The error of the call of the method `m` with `n` arguments, which a view of a text lacks or has only to say
that a text has several lengths (`tests/sweep/string-members/length_method.cases.json`), or that no arguments fit. -/
def lackedSpanMethod (m : Name) (n : Nat) : CheckError :=
  if m == "__merge_with__" then .arityMismatch m 0 (n + 1)
  else if m != "__len__" then .unknownAttribute "StringSpan" m
  else if n == 0 then .ambiguousStringLength else .arityMismatch m 0 n

/-- Whether a use of the member `m` of a view of a text, called when `call`,
is outside the subset. -/
def spanMemberOutside (call : Bool) (m : Name) : Bool :=
  unmodelledSpanMembers.contains m && (call && m != "__merge_with__" || spanValueMembers.contains m)

end MojoGrimoire.Check
