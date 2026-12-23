/-!
How a text is shown as a literal (#238, #1820): by `repr`, which keeps what
ASCII lacks, and by `ascii`, which writes each byte of it as an escape.
-/

namespace MojoGrimoire.Core

/-- The two lowercase hexadecimal digits of the byte `n`. -/
def hexByte (n : Nat) : String :=
  String.singleton (Nat.digitChar (n / 16 % 16)) ++ String.singleton (Nat.digitChar (n % 16))

/-- The escape by a letter of the codepoint `c`, if a literal needs one: a
backslash, a newline, a tab or a carriage return. -/
def letterEscape? (c : Char) : Option String :=
  [('\\', "\\\\"), ('\n', "\\n"), ('\t', "\\t"), ('\r', "\\r")].lookup c

/-- The pieces of the representation of the text `s`, as `repr` and `{!r}` write it: in
single quotes, with a quote, a backslash, a newline, a tab and a carriage return
escaped by a backslash, every other ASCII control character as `\xHH`,
and every other character as it is (`string-literals/repr_str`). -/
def textReprPieces (s : String) : List String :=
  let esc (c : Char) : String :=
    if c == '\'' then "\\'" else (letterEscape? c).getD <|
      if c.toNat < 32 || c.toNat == 127 then "\\x" ++ hexByte c.toNat else String.singleton c
  "'" :: s.toList.map esc ++ ["'"]

/-- The representation of the text `s` (`textReprPieces`). -/
def textRepr (s : String) : String := String.join (textReprPieces s)

/-- What `ascii` gives for the text `s`: its codepoints that ASCII can show,
and every other byte as `\xHH`. The quotes are double ones when `s` has a
single one, and a quote inside is not escaped. -/
def textAscii (s : String) : String :=
  let esc (c : Char) : String := (letterEscape? c).getD <|
    if 32 ≤ c.toNat && c.toNat < 127 then String.singleton c
    else String.join (c.toString.toUTF8.toList.map fun b => "\\x" ++ hexByte b.toNat)
  let quote := if s.contains '\'' then "\"" else "'"
  quote ++ String.join (s.toList.map esc) ++ quote

end MojoGrimoire.Core
