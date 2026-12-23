import MojoGrimoire.Check.ByteLength

/-!
Tests of the names behind a list's `byte_length` (#1218). The sizes in
them are tested in `MojoGrimoireTest.Core.TypeLayout`.
-/

namespace MojoGrimoireTest.Check.ByteLength

open MojoGrimoire.Core MojoGrimoire.Check

#guard [0, 1, 8, 24, 100].all fun k =>
  byteLengthSize (byteLengthName k) == some k && baseName (byteLengthName k) == "byte_length"
#guard ["byte_length", "byte_length$", "byte_length$x", "__len__", "concat$2"].all
  fun m => byteLengthSize m == none

end MojoGrimoireTest.Check.ByteLength
