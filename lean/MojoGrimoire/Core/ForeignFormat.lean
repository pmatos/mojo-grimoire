import MojoGrimoire.Core.FloatRound
import MojoGrimoire.Core.ForeignNumbers

/-!
The format of C's `printf` and its like (#2086): bytes that are written as they
are, and directives that write one argument each.

A directive is `%`, flags, a width, a precision after a point, the size of the
argument and a letter that says how to write it. A width or a precision may be
`*`, which takes it from an argument of its own.
-/

namespace MojoGrimoire.Core

/-- A width or a precision of a directive. -/
inductive FormatCount where
  | given (n : Nat)
  | argument
  deriving DecidableEq, Repr

/-- A directive of a format: `left` is the flag `-`, `signs` the flag `+`,
`spaced` the space, `marked` the flag `#` and `zeros` the flag `0`. `bits` is
how many bits of an integer count. -/
structure Directive where
  left : Bool := false
  signs : Bool := false
  spaced : Bool := false
  marked : Bool := false
  zeros : Bool := false
  width : FormatCount := .given 0
  precision : Option FormatCount := none
  bits : Nat := 32
  letter : UInt8
  deriving DecidableEq, Repr

/-- A piece of a format. -/
inductive DirectivePiece where
  | text (bytes : List UInt8)
  | directive (d : Directive)
  deriving DecidableEq, Repr

/-- The width or precision at the start of `text`, and what comes after it. -/
def countOf : List UInt8 → FormatCount × List UInt8
  | 42 :: rest => (.argument, rest)
  | text => let (n, k) := digitsOf 10 text; (.given n, text.drop k)

/-- How many bits of an integer the size at the start of `text` asks for, and
what comes after it. -/
def sizeOf : List UInt8 → Nat × List UInt8
  | 104 :: 104 :: rest => (8, rest)
  | 104 :: rest => (16, rest)
  | 108 :: 108 :: rest | 108 :: rest | 122 :: rest | 106 :: rest | 116 :: rest => (64, rest)
  | rest => (32, rest)

/-- The directive after a `%`, and what comes after it, if it is complete. -/
def directiveOf (text : List UInt8) : Option (Directive × List UInt8) :=
  let flags := text.takeWhile ([45, 43, 32, 35, 48].contains ·)
  let (width, rest) := countOf (text.drop flags.length)
  let (precision, rest) := match rest with
    | 46 :: rest => let (p, rest) := countOf rest; (some p, rest)
    | rest => (none, rest)
  let (bits, rest) := sizeOf rest
  match rest with
  | letter :: rest =>
    some ({ left := flags.contains 45, signs := flags.contains 43, spaced := flags.contains 32,
            marked := flags.contains 35, zeros := flags.contains 48, width, precision, bits, letter }, rest)
  | [] => none

/-- The pieces of the format `text`, if each directive is complete. `fuel` is at
least the length of the text. -/
def directivePieces : Nat → List UInt8 → Option (List DirectivePiece)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, 37 :: 37 :: rest => return .text [37] :: (← directivePieces fuel rest)
  | fuel + 1, 37 :: rest => do
    let (d, rest) ← directiveOf rest
    return .directive d :: (← directivePieces fuel rest)
  | fuel + 1, text =>
    let plain := text.takeWhile (· != 37)
    return .text plain :: (← directivePieces fuel (text.drop plain.length))

/-! # What a directive writes -/

/-- The bytes of a text of ASCII. -/
def asciiBytes (s : String) : List UInt8 := s.toUTF8.toList

/-- The bytes `front`, a sign or a prefix, and `body` in a field of `width`
bytes. With `zeros` it is filled between the two with the digit 0, and else
with spaces, at the end when the directive says so. -/
def Directive.fill (d : Directive) (width : Nat) (front body : List UInt8) (zeros : Bool) : List UInt8 :=
  let missing := width - (front.length + body.length)
  if d.left then front ++ body ++ List.replicate missing 32
  else if zeros then front ++ List.replicate missing 48 ++ body
  else List.replicate missing 32 ++ front ++ body

/-- The sign that a number has in the text. -/
def Directive.sign (d : Directive) (negative : Bool) : List UInt8 :=
  if negative then [45] else if d.signs then [43] else if d.spaced then [32] else []

/-- What `%d`, `%u`, `%o` and `%x` write for the integer `n`, of which the low
bits count. -/
def Directive.whole (d : Directive) (width : Nat) (precision : Option Nat) (n : Int) : List UInt8 :=
  let low := (n % 2 ^ d.bits).toNat
  let signed := d.letter == 100 || d.letter == 105
  let negative := signed && low ≥ 2 ^ (d.bits - 1)
  let m := if negative then 2 ^ d.bits - low else low
  let base := if d.letter == 111 then 8 else if d.letter == 120 || d.letter == 88 then 16 else 10
  let digits := if m == 0 then [] else asciiBytes (String.ofList (Nat.toDigits base m))
  let least := max (precision.getD 1) (if d.marked && base == 8 then digits.length + 1 else 0)
  let digits := List.replicate (least - digits.length) 48 ++ digits
  let front := if signed then d.sign negative
    else if d.marked && base == 16 && m != 0 then [48, 120] else []
  let upper (c : UInt8) := if d.letter == 88 && 97 ≤ c then c - 32 else c
  (d.fill width (front.map upper) (digits.map upper) (d.zeros && precision.isNone))

/-- The number `q`, not below 0, times ten to the power of `places`, rounded to
a whole number, the even one from the middle. -/
def decimalPlacesOf (q : Rat) (places : Int) : Nat :=
  let n := q.num.natAbs * 10 ^ places.toNat
  let m := q.den * 10 ^ (-places).toNat
  nearestEven (n / m) (n % m) m

/-- The digits of `n` with a point before the last `places` of them, which
`marked` writes also when none follows. -/
def pointed (n places : Nat) (marked : Bool) : String :=
  let digits := toString n
  let digits := String.ofList (List.replicate (places + 1 - digits.length) '0') ++ digits
  let whole := (digits.dropEnd places).toString
  whole ++ (if places > 0 || marked then "." else "") ++ (digits.drop whole.length).toString

/-- The exponent of ten of the first digit that is not 0 of `q`, which is above
0. -/
def decimalExponent (q : Rat) : Int :=
  -- The numbers of digits differ from the exponent by one at most.
  let guess : Int := (toString q.num.natAbs).length - (toString q.den).length
  if decide ((10 : Rat) ^ guess ≤ q) then guess else guess - 1

/-- `q` with one digit before the point and `places` after it, as `%e` rounds
it: the digits as one number, and the exponent. -/
def scientific (q : Rat) (places : Nat) : Nat × Int :=
  if q == 0 then (0, 0) else
  let e := decimalExponent q
  let n := decimalPlacesOf q (places - e)
  if n ≥ 10 ^ (places + 1) then (n / 10, e + 1) else (n, e)

/-- The text of `%e` for the digits `n` and the exponent `e`. -/
def scientificText (n places : Nat) (e : Int) (marked : Bool) : String :=
  let digits := toString e.natAbs
  pointed n places marked ++ (if e < 0 then "e-" else "e+") ++ (if digits.length < 2 then "0" else "") ++ digits

/-- What `%f`, `%e` and `%g` write for the magnitude `q`, with `precision`
digits. -/
def magnitudeText (letter : UInt8) (precision : Nat) (marked : Bool) (q : Rat) : String :=
  if letter == 102 then pointed (decimalPlacesOf q precision) precision marked
  else if letter == 101 then
    let (n, e) := scientific q precision
    scientificText n precision e marked
  else
    let p := max precision 1
    let (n, e) := scientific q (p - 1)
    -- Zeros at the end of the fraction go, unless the directive is marked.
    let trim (n places : Nat) : Nat × Nat :=
      if marked then (n, places) else
      let zeros := min places ((toString n).toList.reverse.takeWhile (· == '0')).length
      if n == 0 then (0, 0) else (n / 10 ^ zeros, places - zeros)
    if e < -4 || (p : Int) ≤ e then
      let (n, places) := trim n (p - 1)
      scientificText n places e marked
    else
      let places := ((p : Int) - 1 - e).toNat
      let (n, places) := trim (decimalPlacesOf q places) places
      pointed n places marked

/-- What `%f`, `%e` and `%g` write for the `Float64` `x`. -/
def Directive.float (d : Directive) (width : Nat) (precision : Option Nat) (x : ScalarFloat) : List UInt8 :=
  let small := if d.letter < 97 then d.letter + 32 else d.letter
  let (text, finite) := match x.value with
    | .finite q => (magnitudeText small (precision.getD 6) d.marked (if q < 0 then -q else q), true)
    | .negativeZero => (magnitudeText small (precision.getD 6) d.marked 0, true)
    | .infinity _ => ("inf", false)
    | .nan => ("nan", false)
  let text := if d.letter < 97 then text.toUpper else text
  d.fill width (d.sign x.negative) (asciiBytes text) (d.zeros && finite)

/-- What `%s` and `%c` write for `bytes`. -/
def Directive.bytes (d : Directive) (width : Nat) (bytes : List UInt8) : List UInt8 := d.fill width [] bytes false

end MojoGrimoire.Core
