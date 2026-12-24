import MojoGrimoire.Core.FloatOps

/-!
What the C functions on numbers compute (#1907, #2086), without the memory that
they read and write: a number from a text (`strtoull`, `strtoll`, `strtod`),
and the numbers of any size of GMP.
-/

namespace MojoGrimoire.Core

/-- The value of the byte `c` as a digit, a letter counting from 10 on. -/
def digitOf (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c && c ≤ 122 then some (c.toNat - 87)
  else if 65 ≤ c && c ≤ 90 then some (c.toNat - 55)
  else none

/-- The byte `c` as C's `tolower` gives it: only the capital letters of ASCII
change. -/
def lowerByte (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- The bytes that `strtoull` skips before a number. -/
def isBlank (c : UInt8) : Bool := c == 32 || (9 ≤ c && c ≤ 13)

/-- The number that the digits of the base `b` at the start of `text` write, and
how many they are. -/
def digitsOf (b : Nat) (text : List UInt8) : Nat × Nat :=
  let ds := text.map digitOf |>.takeWhile fun d => d.any (· < b)
  (ds.foldl (fun n d => n * b + d.getD 0) 0, ds.length)

/-- The bytes of `text` after the blanks at its start and a sign, and whether
that is a minus. -/
def signOf (text : List UInt8) : Bool × List UInt8 :=
  match text.dropWhile isBlank with
  | 45 :: rest => (true, rest)
  | 43 :: rest => (false, rest)
  | rest => (false, rest)

/-- The whole number of the base `base` at the start of `text`, as C reads it:
whether it has a minus, its magnitude, and the index in the text after its last
digit, which is 0 when there is no digit. It is nothing for a base that is
none. -/
def readWhole (text : List UInt8) (base : Int) : Option (Bool × Nat × Nat) := do
  guard (!(base < 0 || base == 1 || base > 36))
  let (negative, rest) := signOf text
  let prefixed : Bool := match rest with
    | 48 :: x :: d :: _ => (x == 120 || x == 88) && (digitOf d).any (· < 16)
    | _ => false
  let b := if base != 0 then base.toNat else if prefixed then 16 else if rest.head? == some 48 then 8 else 10
  let rest := if b == 16 && prefixed then rest.drop 2 else rest
  let (n, k) := digitsOf b rest
  return (negative, n, if k == 0 then 0 else text.length - rest.length + k)

/-- What a function of C that reads a number gives: the number, the index in
the text that it stores at `end`, if it stores one, and the number of the error
that it notes, if it notes one. -/
structure NumberRead (α : Type) where
  value : α
  stop : Option Nat
  error : Option Nat := none

/-- The number of the error of a result out of range, and of an argument that
the function does not take. -/
def rangeError : Nat := 34

/-- The number of the error of an argument that a function of C does not take. -/
def argumentError : Nat := 22

/-- `strtoull(text, end, base)`, where `text` is what stands before the first
zero byte. -/
def readUnsigned (text : List UInt8) (base : Int) : NumberRead UInt64 :=
  match readWhole text base with
  | none => ⟨0, none, some argumentError⟩
  | some (negative, n, stop) =>
    if n ≥ 2 ^ 64 then ⟨UInt64.ofNat (2 ^ 64 - 1), some stop, some rangeError⟩
    else ⟨if negative then 0 - UInt64.ofNat n else UInt64.ofNat n, some stop, none⟩

/-- `strtoll(text, end, base)`: a number out of range gives the nearest
`Int`. -/
def readSigned (text : List UInt8) (base : Int) : NumberRead Int :=
  match readWhole text base with
  | none => ⟨0, none, some argumentError⟩
  | some (negative, n, stop) =>
    let n : Int := if negative then -n else n
    if n ≥ 2 ^ 63 then ⟨2 ^ 63 - 1, some stop, some rangeError⟩
    else if n < -2 ^ 63 then ⟨-2 ^ 63, some stop, some rangeError⟩
    else ⟨n, some stop, none⟩

/-- The digits of the base `b` with at most one point among them at the start
of `text`: the number that they write without the point, how many follow it,
and what comes after them. It is nothing when there is no digit. -/
def pointDigits (b : Nat) (text : List UInt8) : Option (Nat × Nat × List UInt8) :=
  let (n, k) := digitsOf b text
  let (m, places, rest) := match text.drop k with
    | 46 :: rest =>
      let (_, j) := digitsOf b rest
      ((digitsOf b (text.take k ++ rest)).1, j, rest.drop j)
    | rest => (n, 0, rest)
  if k + places == 0 then none else some (m, places, rest)

/-- The exponent at the start of `text` after the small letter `mark`, and what
comes after it. Without one the exponent is 0. -/
def exponentOf (mark : UInt8) (text : List UInt8) : Int × List UInt8 :=
  match text with
  | c :: rest =>
    let (negative, digits) := match rest with
      | 45 :: rest => (true, rest)
      | 43 :: rest => (false, rest)
      | rest => (false, rest)
    let (n, k) := digitsOf 10 digits
    if lowerByte c != mark || k == 0 then (0, text) else (if negative then -(n : Int) else n, digits.drop k)
  | [] => (0, text)

/-- `m * b ^ e` as a number of the format `f`, and whether it is out of range:
too large, or below the smallest normal number and not exact. A power that is
far out of range is never computed. -/
def scaledFloat (f : FloatFormat) (negative : Bool) (m b : Nat) (e : Int) : ScalarFloat × Bool :=
  let far : Int := 1100
  if m == 0 then (.round f (.zero negative), false)
  else if e > far then (.round f (.infinity negative), true)
  else if e < -(m.log2 : Int) - far then (.round f (.zero negative), true)
  else
    let q : Rat := mkRat (m * b ^ e.toNat) (b ^ (-e).toNat)
    let x := ScalarFloat.round f (.finite (if negative then -q else q))
    let small := x.magnitude < f.hiddenBit && x.value.order? (.finite (if negative then -q else q)) != some .eq
    (if x.magnitude == 0 then .round f (.zero negative) else x, x.value.isInfinite || small)

/-- `strtod(text, end)`, and `strtof` for the format of a `Float32`: the longest
number at the start of `text`, rounded once. -/
def readFloat (f : FloatFormat) (text : List UInt8) : NumberRead ScalarFloat :=
  let (negative, rest) := signOf text
  let small := rest.map lowerByte
  let made (x : ScalarFloat × Bool) (rest : List UInt8) : NumberRead ScalarFloat :=
    ⟨x.1, some (text.length - rest.length), if x.2 then some rangeError else none⟩
  let word (s : String) := s.toUTF8.toList
  let decimal : NumberRead ScalarFloat := match pointDigits 10 rest with
    | none => ⟨.round f (.finite 0), some 0, none⟩
    | some (m, places, rest) =>
      let (e, rest) := exponentOf 101 rest
      made (scaledFloat f negative m 10 (e - places)) rest
  if (word "inf").isPrefixOf small then
    made (.round f (.infinity negative), false) (rest.drop (if (word "infinity").isPrefixOf small then 8 else 3))
  else if (word "nan").isPrefixOf small then
    let inner := (small.drop 4).takeWhile fun c => (digitOf c).isSome || c == 95
    let named := small[3]? == some 40 && small[4 + inner.length]? == some 41
    if named && !inner.isEmpty then
      -- The bits that the text in the parentheses asks for are not those of a number.
      made (.round f .nan, false) (rest.drop (5 + inner.length))
    else made (.round f .nan, false) (rest.drop (if named then 5 else 3))
  else if (word "0x").isPrefixOf small then
    match pointDigits 16 (rest.drop 2) with
    | none => decimal
    | some (m, places, rest) =>
      let (e, rest) := exponentOf 112 rest
      made (scaledFloat f negative m 2 (e - 4 * places)) rest
  else decimal

/-! # Numbers of any size -/

/-- The number whose digits of the base `b` are `ds`, the lowest first. -/
def ofDigits (b : Nat) (ds : List Nat) : Nat := ds.foldr (fun d n => d + b * n) 0

/-- The lowest `k` digits of the base `b` of `n`, the lowest first. -/
def lowDigits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => n % b :: lowDigits b k (n / b)

/-- How many digits of the base `2 ^ k` the number `n` has: none for 0. -/
def digitCount (k n : Nat) : Nat := if n == 0 then 0 else n.log2 / k + 1

/-- How a list of words stands in memory: whether its first word is the
highest, how many bytes a word has, whether its first byte is the highest, and
how many of its bits, from the highest on, are not used. -/
structure WordOrder where
  highFirst : Bool
  size : Nat
  bigEndian : Bool
  nails : Nat

/-- The bits of a word that count. -/
def WordOrder.bits (o : WordOrder) : Nat := 8 * o.size - o.nails

/-- The order that the arguments of `__gmpz_import` and `__gmpz_export` give, if
GMP takes them: 0 for the order of bytes is the machine's own. -/
def WordOrder.of? (order size endian nails : Int) : Option WordOrder :=
  if (order != 1 && order != -1) || endian < -1 || endian > 1 || nails < 0 || 8 * size ≤ nails then none
  else some ⟨order == 1, size.toNat, endian == 1, nails.toNat⟩

/-- `xs` cut into pieces of `k` elements. -/
def pieces {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | n + 1, xs => xs.take k :: pieces k n (xs.drop k)

/-- What `__gmpz_import` makes of `count` words with the bytes `bytes`. -/
def importNumber (o : WordOrder) (count : Nat) (bytes : List UInt8) : Nat :=
  let word (bs : List UInt8) := ofDigits 256 ((if o.bigEndian then bs.reverse else bs).map (·.toNat))
  let words := (pieces o.size count bytes).map (word · % 2 ^ o.bits)
  ofDigits (2 ^ o.bits) (if o.highFirst then words.reverse else words)

/-- The bytes that `__gmpz_export` writes for the magnitude of `n`, and how many
words they are. -/
def exportNumber (o : WordOrder) (n : Int) : List UInt8 × Nat :=
  let count := digitCount o.bits n.natAbs
  let words := lowDigits (2 ^ o.bits) count n.natAbs
  let word (w : Nat) : List UInt8 :=
    let bs := (lowDigits 256 o.size w).map UInt8.ofNat
    if o.bigEndian then bs.reverse else bs
  ((if o.highFirst then words.reverse else words).flatMap word, count)

/-- `__gmpz_sizeinbase(n, b)` where the model has it: how many digits of the
base `b` the magnitude of `n` has, and 1 for 0. For the base 10 GMP multiplies
the number of bits by a logarithm, so its answer is 1 too large for some. -/
def sizeInBase? (n : Int) (b : Int) : Option Nat :=
  let bits := max 1 (digitCount 1 n.natAbs)
  if n == 0 then some 1
  else if [2, 4, 8, 16, 32].contains b then
    let k := b.toNat.log2
    some ((bits + k - 1) / k)
  else if b == 10 then some (0x4d104d427de7fbcd * bits / 2 ^ 64 + 1)
  else none

/-- What the function `f` of GMP stores in its first argument, when the others
are the numbers `a` and `b`: `none` for a function that the model does not
have, or a division by 0, which stops the program. -/
def gmpResult? (f : String) (a b : Int) : Option Int :=
  match f with
  | "__gmpz_mul" => some (a * b)
  | "__gmpz_gcd" => some (Int.gcd a b)
  | "__gmpz_tdiv_q" => if b == 0 then none else some (a.tdiv b)
  | "__gmpz_tdiv_r" => if b == 0 then none else some (a.tmod b)
  | "__gmpz_pow_ui" | "__gmpz_ui_pow_ui" => if b < 0 then none else some (a ^ b.toNat)
  | _ => none

end MojoGrimoire.Core
