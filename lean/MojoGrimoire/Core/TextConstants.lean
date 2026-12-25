import MojoGrimoire.Core.Types

/-!
The numbers among the constants of `String` (#238).

A `String` keeps a text of up to 23 bytes in its own three words, and any
other in memory that several of them may share. The constants say how: how
many bytes fit, the bits of the last word that tell the two apart, and where
that word keeps the length of a text that fits. Each has two names. None depends on a value.
-/

namespace MojoGrimoire.Core

/-- The numbers of `String` by name. -/
def textNumbers : List (Name × Int) :=
  [("_inline_capacity", 23), ("_inline_length_start", 56), ("_inline_length_mask", 0x1F * 2 ^ 56),
    ("_ref_count_size", 8), ("_flag_has_nul_terminator", 2 ^ 61), ("_flag_is_ref_counted", 2 ^ 62),
    ("_flag_is_inline", -2 ^ 63), ("_niche_flags", -2 ^ 62)]

/-- The number that the member `m` of `String` is, by either of its two names: `_inline_capacity` is
`INLINE_CAPACITY` too. The last one has one name. -/
def textNumber? (m : Name) : Option Int :=
  textNumbers.lookup m <|> (textNumbers.dropLast.find? fun (x, _) => (x.drop 1).toString.toUpper == m).map (·.2)

end MojoGrimoire.Core
