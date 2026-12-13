import MojoGrimoire.Core.Layout

/-!
Layout observations on the pinned target (#1218). The sizes come from
one-element lists and the alignments from independent `std.sys` queries.
The former count the complete stride of each element. Layout has no
capacity input.
-/

namespace MojoGrimoireTest.Core.Layout

open MojoGrimoire.Core

private def dimensions (l : Layout) : Nat × Nat :=
  (l.size, l.alignment.bytes)

#guard dimensions .int == (8, 8)
#guard dimensions .bool == (1, 1)
#guard dimensions .list == (24, 8)
#guard dimensions (.array .bool 17) == (17, 1)
#guard dimensions (.array (.array .int 2) 3) == (48, 8)
#guard dimensions (.array .list 3) == (72, 8)

-- Padding before a word and after the last byte, with no gaps
-- between consecutive byte fields.
#guard dimensions (.aggregate [.bool, .bool, .bool]) == (3, 1)
#guard dimensions (.aggregate [.int, .bool, .bool]) == (16, 8)
#guard dimensions (.aggregate [.bool, .int, .bool]) == (24, 8)
#guard dimensions (.aggregate [.bool, .list, .bool]) == (40, 8)
#guard dimensions (.aggregate [.bool, .array .bool 8, .bool]) == (10, 1)

-- Tail padding belongs to the inner struct, even when followed by
-- another byte in its parent.
private def child := Layout.aggregate [.int, .bool]

#guard dimensions (.aggregate [child, .bool]) == (24, 8)
#guard dimensions (.array child 2) == (32, 8)
#guard dimensions (.aggregate [.bool, child, .bool]) == (32, 8)

-- A count of zero preserves the alignment of the element.
private def empty := Layout.aggregate []
private def zero := Layout.array .int 0

#guard dimensions empty == (0, 1)
#guard dimensions (.array empty 2) == (0, 1)
#guard dimensions zero == (0, 8)
#guard dimensions (.array zero 2) == (0, 8)
#guard dimensions (.aggregate [.bool, empty, .bool]) == (2, 1)
#guard dimensions (.aggregate [.bool, zero, .bool]) == (16, 8)
#guard dimensions (.aggregate [.bool, .aggregate [zero], .bool]) == (16, 8)

#guard Layout.int.occupiedBytes 0 == 0
#guard Layout.int.occupiedBytes 3 == 24
#guard Layout.bool.occupiedBytes 3 == 3
#guard Layout.list.occupiedBytes 3 == 72
#guard child.occupiedBytes 2 == 32
#guard zero.occupiedBytes 3 == 0
#guard empty.occupiedBytes 2 == 0

-- Arithmetic boundaries only. No allocation of these counts is needed.
#guard Layout.bool.occupiedBytes (2 ^ 63 - 1) == 9223372036854775807
#guard Layout.int.occupiedBytes (2 ^ 60) == -9223372036854775808
#guard Layout.int.occupiedBytes (2 ^ 61 + 1) == 8

end MojoGrimoireTest.Core.Layout
