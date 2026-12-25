import MojoGrimoire.Core.Types

/-!
The members of `Codepoint` (#1820), beside the text that declares those that a
program can call here (`MojoGrimoire.Parse.codepointSource`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The methods of `Codepoint` that no operation here covers. -/
def unmodelledCodepointMembers : List Name :=
  ["ord", "copy", "_is_ascii_printable", "unsafe_decode_utf8_codepoint", "unsafe_write_utf8"]

end MojoGrimoire.Check
