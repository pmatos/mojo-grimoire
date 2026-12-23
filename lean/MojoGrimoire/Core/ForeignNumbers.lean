/-!
What the C functions on whole numbers compute (#1907), without the memory that
they read and write: a number from a text (`strtoull`), and the numbers of any
size of GMP.
-/

namespace MojoGrimoire.Core

/-- The value of the byte `c` as a digit, a letter counting from 10 on. -/
def digitOf (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c && c ≤ 122 then some (c.toNat - 87)
  else if 65 ≤ c && c ≤ 90 then some (c.toNat - 55)
  else none

/-- The bytes that `strtoull` skips before a number. -/
def isBlank (c : UInt8) : Bool := c == 32 || (9 ≤ c && c ≤ 13)

/-- The number that the digits of the base `b` at the start of `text` write, and
how many they are. -/
def digitsOf (b : Nat) (text : List UInt8) : Nat × Nat :=
  let ds := text.map digitOf |>.takeWhile fun d => d.any (· < b)
  (ds.foldl (fun n d => n * b + d.getD 0) 0, ds.length)

/-- `strtoull(text, end, base)`, where `text` is what stands before the first
zero byte: the number, and the index in the text that it stores at `end`, if it
stores one. -/
def readUnsigned (text : List UInt8) (base : Int) : UInt64 × Option Nat := Id.run do
  if base < 0 || base == 1 || base > 36 then return (0, none)
  let rest := text.dropWhile isBlank
  let (negative, rest) := match rest with
    | 45 :: rest => (true, rest)
    | 43 :: rest => (false, rest)
    | rest => (false, rest)
  let prefixed : Bool := match rest with
    | 48 :: x :: d :: _ => (x == 120 || x == 88) && (digitOf d).any (· < 16)
    | _ => false
  let b := if base != 0 then base.toNat else if prefixed then 16 else if rest.head? == some 48 then 8 else 10
  let rest := if b == 16 && prefixed then rest.drop 2 else rest
  let (n, k) := digitsOf b rest
  if k == 0 then return (0, some 0)
  let stop := text.length - rest.length + k
  if n ≥ 2 ^ 64 then return (UInt64.ofNat (2 ^ 64 - 1), some stop)
  return (if negative then 0 - UInt64.ofNat n else UInt64.ofNat n, some stop)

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
