import MojoGrimoire.Core.FloatRound
import MojoGrimoire.Core.Integer
import MojoGrimoire.Core.TextRepr

/-!
Numbers read from text (#1820): `Int(t)`, `atol(t, base)`, and `Float64(t)`
or `atof(t)`.

Both skip whitespace around the number and take one sign. What is no number
is an error whose message quotes the text and names what is wrong.
-/

namespace MojoGrimoire.Core

/-- The codepoints that a number, and `strip` without an argument, count as
whitespace: the ASCII ones, with the three separators U+001C through U+001E,
but not U+001F. -/
def asciiSpace (c : Char) : Bool :=
  c == ' ' || ('\t' ≤ c && c ≤ '\r') || ('\x1c' ≤ c && c ≤ '\x1e')

/-- The value of the letter or digit `c` as a digit, below 36. -/
def digitValue? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if c.isAlpha then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

/-- The base that the prefix of a number chooses: `0x`, `0o` or `0b`, in
either case. -/
def prefixBase? : List Char → Option (Nat × List Char)
  | '0' :: c :: rest =>
    ([('x', 16), ('o', 8), ('b', 2)].lookup c.toLower).map (·, rest)
  | _ => none

/-- The magnitude of the digits `cs` in the base `b`, at most `limit`, or
whether it is too large. A single `_` may stand between two digits; `ready`
says whether the last codepoint read was a digit. Any codepoint but
whitespace after a magnitude that no further digit fits is too large, before
its own spelling is checked. -/
def readDigits (b limit : Nat) : Nat → Bool → List Char → Except Bool Nat
  | n, ready, [] => if ready then .ok n else .error false
  | n, ready, c :: cs =>
    if n > limit / b && !asciiSpace c then .error true
    else if c == '_' then if ready then readDigits b limit n false cs else .error false
    else match digitValue? c with
      | some d =>
        if d ≥ b then .error false
        else if n * b + d > limit then .error true
        else readDigits b limit (n * b + d) true cs
      | none => .error false

/-- The integer that `text` spells in the base `base`, from 2 to 36, or 0 for
the base that its prefix chooses, and 10 without one. A prefix is taken when
it fits the base, and one `_` may follow it. In base 0 a number with no
prefix begins with 0 only when nothing but zeros follows, not even
whitespace. -/
def integerOfText (text : String) (base : Int := 10) : Except String Int := do
  if base != 0 && (base < 2 || base > 36) then throw "Base must be >= 2 and <= 36, or 0."
  let message (large : Bool) :=
    s!"String is not convertible to integer with base {base}: '{text}'" ++
      (if large then " String expresses an integer too large to store in Int." else "")
  let cs := text.toList.dropWhile asciiSpace
  let negative := cs.head? == some '-'
  let cs := if negative || cs.head? == some '+' then cs.drop 1 else cs
  let written := (prefixBase? cs).filter fun (b, _) => base == 0 || base == b
  if written.isNone && base == 0 && cs.head? == some '0' && !cs.all (fun c => c == '0' || c == '_') then
    throw (message false)
  let digits := match written with
    | some (_, '_' :: rest) => rest
    | some (_, rest) => rest
    | none => cs
  let b := (written.map (·.1)).getD (if base == 0 then 10 else base.toNat)
  let limit := if negative then 2 ^ 63 else 2 ^ 63 - 1
  match readDigits b limit 0 false (digits.reverse.dropWhile asciiSpace).reverse with
  | .ok n => pure (if negative then -(n : Int) else n)
  | .error large => throw (message large)

/-- The decimal digits at the start of `cs`: their value after `n`, how many
there are after `count`, and what follows them. -/
def leadingDigits (n count : Nat) : List Char → Nat × Nat × List Char
  | c :: cs =>
    if c.isDigit then leadingDigits (10 * n + (c.toNat - '0'.toNat)) (count + 1) cs
    else (n, count, c :: cs)
  | [] => (n, count, [])

/-- The unsigned decimal number that `cs` spell from their first to their
last codepoint, as a coefficient and the power of ten that it is times:
digits with at most one point among them, then an exponent if any. -/
def decimalOf? (cs : List Char) : Option (Nat × Int) := do
  let (whole, n, rest) := leadingDigits 0 0 cs
  let (coefficient, places, rest) := match rest with
    | '.' :: rest => leadingDigits whole 0 rest
    | _ => (whole, 0, rest)
  guard (n + places > 0)
  match rest with
  | [] => some (coefficient, -(places : Int))
  | e :: rest => do
    guard (e == 'e' || e == 'E')
    let negative := rest.head? == some '-'
    let (magnitude, count, rest) :=
      leadingDigits 0 0 (if negative || rest.head? == some '+' then rest.drop 1 else rest)
    guard (count > 0 && rest.isEmpty)
    some (coefficient, (if negative then -(magnitude : Int) else magnitude) - places)

/-- The `Float64` closest to what `text` spells, the even one of two. An `f`,
an `F` or `Ff` may end the number, and the names of infinity and of the value that
is no number are taken in any case. A number too large is infinite, and one too
small is zero. -/
def floatOfText (text : String) : Except String ScalarFloat := do
  let bad := s!"String is not convertible to float: {textRepr text}"
  if text.isEmpty || text == "." then throw bad
  let cs := ((text.toList.dropWhile asciiSpace).reverse.dropWhile asciiSpace).reverse
  let negative := cs.head? == some '-'
  let cs := if negative || cs.head? == some '+' then cs.drop 1 else cs
  if ["inf", "infinity", "infinityf"].contains (String.ofList cs).toLower then
    return .round .float64 (.infinity negative)
  let cs := ['f', 'F'].foldl (fun cs c => if cs.getLast? == some c then cs.dropLast else cs) cs
  if (String.ofList cs).toLower == "nan" then return .round .float64 .nan
  let fits (c : Option Char) := c.any fun c => c.isDigit || c == '.'
  let shown := String.ofList cs
  let wrong (which : String) :=
    s!"{bad}. The {which} character of '{shown}' should be a digit or dot to convert it to a float."
  if !fits cs.head? then throw (wrong "first")
  if !fits cs.getLast? then throw (wrong "last")
  match decimalOf? cs with
  | some (coefficient, exponent) => pure (.ofDecimal .float64 negative coefficient exponent)
  | none => throw s!"{bad}. Invalid character(s) in the number: '{shown}'"

end MojoGrimoire.Core
