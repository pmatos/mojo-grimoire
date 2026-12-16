/-!
String prefix and suffix tests with optional byte offsets (#238).

`String("abc").startswith("c", -1, -1)` is true.
Only the end treats `-1` specially. A start past the last boundary stays
past it, so even `String("abc").endswith("", 4)` is false.

Positions use exact arithmetic, including at the limits of Mojo Int.
The byte comparison uses Lean's `String.Slice.Pattern.Internal.memcmpStr`
to compare just the candidate range, without copying the text. Its
`memcmpStr_eq_true_iff` characterizes equality of the two byte ranges.
-/

namespace MojoGrimoire.Core

/-- Test the bytes at the chosen edge of the half-open interval.
Offsets into the text are required to lie on code point boundaries. -/
def stringAffixMatches (text word : String) (startByte endByte : Int) (fromEnd : Bool) : Bool :=
  let length := text.utf8ByteSize
  let offset (i : Int) := (if i < 0 then (length : Int) + i else i).toNat
  let first := offset startByte
  let stop := if endByte == -1 then length else min length (offset endByte)
  let width := word.utf8ByteSize
  if fits : first + width ≤ stop then
    let pos := if fromEnd then stop - width else first
    have upper : stop ≤ length := by
      unfold stop
      split <;> omega
    have valid : pos + width ≤ length := by
      unfold pos
      split <;> omega
    String.Slice.Pattern.Internal.memcmpStr text word ⟨pos⟩ 0 word.rawEndPos valid (by simp)
  else false

/-- `text.startswith(word, start, end)` compares at the start of the interval. -/
def stringStartsWith (text word : String) (startByte : Int := 0) (endByte : Int := -1) : Bool :=
  stringAffixMatches text word startByte endByte (fromEnd := false)

/-- `text.endswith(word, start, end)` compares at the end of the interval. -/
def stringEndsWith (text word : String) (startByte : Int := 0) (endByte : Int := -1) : Bool :=
  stringAffixMatches text word startByte endByte (fromEnd := true)

end MojoGrimoire.Core
