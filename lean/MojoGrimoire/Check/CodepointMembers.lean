import MojoGrimoire.Check.Errors
import MojoGrimoire.Core.TextView

/-!
The members of `Codepoint` (#1820), beside the text that declares those that a
program can call here (`MojoGrimoire.Parse.codepointSource`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The methods of `Codepoint` that no operation here covers. -/
def unmodelledCodepointMembers : List Name :=
  ["from_u32", "ord", "copy", "_is_ascii_printable", "unsafe_decode_utf8_codepoint", "unsafe_write_utf8"]

/-- The other methods of `Codepoint`. -/
def codepointMembers : List Name :=
  ["__init__", "__int__", "to_u32", "write_to", "write_repr_to", "utf8_byte_length", "is_ascii",
   "is_ascii_digit", "is_ascii_upper", "is_ascii_lower", "is_ascii_printable", "is_posix_space",
   "is_python_space", "__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__"]

/-- The error of the method `m` of a `Codepoint` named without a call, if it
has one: `ambiguousCall` for one of several forms, and otherwise that of a
closure (`bc_*`). -/
def boundCodepointMember (m : Name) : Option CheckError :=
  if m == "__init__" || m == "ord" then some (.ambiguousCall m)
  else if (codepointMembers ++ unmodelledCodepointMembers).contains m then some (.unsupportedBoundMethod m)
  else none

end MojoGrimoire.Check
