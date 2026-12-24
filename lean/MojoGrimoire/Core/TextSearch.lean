import MojoGrimoire.Core.StringAffix
import MojoGrimoire.Core.TextNumbers

/-!
Where one text occurs in another, and what a text is made of (#1820).
A position is a number of bytes.
-/

namespace MojoGrimoire.Core

/-- The position of the first occurrence of `sub` in `text` that begins at
`start` or later, or of the last one when `last` holds. A negative `start`
counts from the end, and stops at 0; one past the end finds nothing. The
empty text occurs at every position. -/
def textFind (text sub : String) (start : Int) (last : Bool) : Option Nat :=
  let n : Int := text.utf8ByteSize
  let first := if start < 0 then max (start + n) 0 else start
  if first > n then none else
  let places := List.range' first.toNat (n - first + 1).toNat
  (if last then places.reverse else places).find? fun (i : Nat) =>
    stringAffixMatches text sub i (-1) (fromEnd := false)

/-- The codepoints that `split` without a separator and `is_ascii_whitespace`
count as whitespace: those of `asciiSpace` and three that ASCII lacks. -/
def wideSpace (c : Char) : Bool :=
  asciiSpace c || c == '\u0085' || c == '\u2028' || c == '\u2029'

/-- Whether `text` is not empty and holds only whitespace (`wideSpace`). -/
def onlySpace (text : String) : Bool := !text.isEmpty && text.all wideSpace

/-- Whether the character `c` ends a line for `splitlines`. -/
def endsLine (c : Char) : Bool :=
  ['\n', '\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e', '\u0085', '\u2028', '\u2029'].contains c

/-- Whether `text` is not empty and holds only characters that end a line. -/
def onlyNewlines (text : String) : Bool := !text.isEmpty && text.all endsLine

/-- Whether every byte of `text` is a character that ASCII can show. -/
def onlyPrintable (text : String) : Bool := text.all fun c => 32 ≤ c.toNat && c.toNat < 127

/-- The number of the one codepoint of `text`, or the message of the error
that `ord` raises. -/
def textOrd (text : String) : Except String Nat :=
  match text.toList with
  | [c] => .ok c.toNat
  | [] => .error "ord() expected a single codepoint, but got an empty string"
  | cs => .error s!"ord() expected a single codepoint, but got a string of {cs.length} codepoints: '{text}'"

/-- The codepoint with the number `n`: none for a surrogate or a number past
the last one. -/
def codepoint? (n : Int) : Option Char :=
  if h : 0 ≤ n ∧ n.toNat.isValidChar then some (Char.ofNatAux n.toNat h.2) else none

/-- The constants of `String` by name, each a literal. -/
def textConstants : List (String × String) :=
  let lower := "abcdefghijklmnopqrstuvwxyz"
  let upper := "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
  let digits := "0123456789"
  let punctuation := "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~"
  [("digits", digits), ("ascii_lowercase", lower), ("ascii_uppercase", upper),
    ("ascii_letters", lower ++ upper), ("hex_digits", digits ++ "abcdef" ++ "ABCDEF"),
    ("oct_digits", "01234567"), ("punctuation", punctuation),
    ("printable", digits ++ lower ++ upper ++ punctuation ++ " \t\n\r\x0b\x0c")]

end MojoGrimoire.Core
