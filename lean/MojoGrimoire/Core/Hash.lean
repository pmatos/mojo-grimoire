import MojoGrimoire.Core.Number

/-!
The hash of a value (#1770). It decides in which slot of its table a
dictionary or a set keeps a key (`MojoGrimoire.Core.HashTable`), and so in
which order the pairs are copied and destroyed.

A hasher is one word of 64 bits. It takes the parts of a value in turn, and
gives the hash at the end. All sums and products are modulo $`2^{64}`. The
rule was found by probing alone (`tests/sweep/dict/README.md`, point 9).
-/

namespace MojoGrimoire.Core

/-- The two halves of the 128-bit product of `a` and `b`, combined by an
exclusive or. -/
def foldedProduct (a b : UInt64) : UInt64 :=
  let product := a.toNat * b.toNat
  .ofNat product ^^^ .ofNat (product >>> 64)

/-- The word `x` rotated to the left by `n` bits, modulo 64. -/
def rotatedLeft (x n : UInt64) : UInt64 := x <<< n ||| x >>> (0 - n)

namespace Hasher

/-- The state before the first part. -/
def startWord : UInt64 := 0x243f6a8885a308d3

/-- The word added before two words are taken at once, and the factor of
the last step. -/
def pad : UInt64 := 0x13198a2e03707344

/-- What the first of two words taken at once is combined with. -/
def firstPad : UInt64 := 0xa4093822299f31d0

/-- What the second of two words taken at once is combined with. -/
def secondPad : UInt64 := 0x082efa98ec4e6c89

/-- The factor of every step that takes a single word. -/
def multiplier : UInt64 := 6364136223846793005

end Hasher

/-- The state of a hash that has taken some parts of a value. -/
structure Hasher where
  state : UInt64 := Hasher.startWord
  deriving DecidableEq, Repr

namespace Hasher

/-- Take one word. -/
def word (h : Hasher) (x : UInt64) : Hasher :=
  ⟨foldedProduct (h.state ^^^ x) multiplier⟩

/-- Take two words at once. -/
def twoWords (h : Hasher) (x y : UInt64) : Hasher :=
  ⟨rotatedLeft ((h.state + pad) ^^^ foldedProduct (x ^^^ firstPad) (y ^^^ secondPad)) 23⟩

/-- The hash of the parts taken so far. -/
def finish (h : Hasher) : UInt64 := rotatedLeft (foldedProduct h.state pad) h.state

/-- Take a scalar of `width` bits, whose encoding is `bits`, without
extending its sign. One of at most 64 bits is one word, one of 128 its low
and its high word, and one of 256 its low half, then its high half. -/
def scalar (h : Hasher) (width bits : Nat) : Hasher :=
  let part (i : Nat) : UInt64 := .ofNat (bits >>> (64 * i))
  if width ≤ 64 then h.word (part 0)
  else if width ≤ 128 then h.twoWords (part 0) (part 1)
  else (h.twoWords (part 0) (part 1)).twoWords (part 2) (part 3)

/-- Take a `Bool`. -/
def bool (h : Hasher) (b : Bool) : Hasher := h.word (if b then 1 else 0)

/-- The encoding of a number in memory, in which both zeros of a
floating-point type are the positive one. -/
def encoding (x : Number) : Nat :=
  match x with
  | .int x => x.bits.toNat
  | .bool b => b.toNat
  | .float x => if x.value == .negativeZero then 0 else x.bits.toNat
  | .special x => if x.value == .negativeZero then 0 else x.bits.toNat
  | .literal _ => 0

/-- Take a number. The two zeros of a floating-point type are equal, and
have the hash of the positive one. -/
def number (h : Hasher) (x : Number) : Hasher :=
  match x.settled with
  | .int x => h.scalar x.kind.width x.bits.toNat
  | .bool b => h.bool b
  | .float x => h.scalar x.format.width (encoding (.float x))
  | .special x => h.scalar x.format.width (encoding (.special x))
  | .literal _ => h

/-- Take the lanes `xs` of a vector, numbers of `width` bits: two lanes at a time
are two words, without extending a sign, and each wider lane is taken as a
number of its type. -/
def lanes (h : Hasher) (width : Nat) : List Number → Hasher
  | x :: y :: rest =>
    let h := if width ≤ 64 then h.twoWords (.ofNat (encoding x)) (.ofNat (encoding y))
      else (h.scalar width (encoding x)).scalar width (encoding y)
    h.lanes width rest
  | _ => h

/-- The `n` bytes of `bytes` from the offset `i`, the first in the lowest
bits. -/
def bytesAt (bytes : ByteArray) (i n : Nat) : UInt64 :=
  (List.range n).foldr (fun k word => word <<< 8 ||| (bytes.get! (i + k)).toUInt64) 0

/-- Take the bytes `bytes`: their number, then two words at a time.
More than 16 bytes give the last 16 first, then each block of 16 from the
start that ends before the last byte. Fewer give their beginning
and their end, which may overlap: 8 bytes of each, or 4 when there are no more
than 8. Two or three bytes give the first two and the last, one
byte stands for both words, and no bytes give two zeros. -/
def bytes (h : Hasher) (bytes : ByteArray) : Hasher :=
  let n := bytes.size
  let h : Hasher := ⟨(h.state + .ofNat n) * multiplier⟩
  let ends (h : Hasher) (i j k : Nat) := h.twoWords (bytesAt bytes i k) (bytesAt bytes j k)
  if n > 16 then
    (List.range ((n - 1) / 16)).foldl (fun h block => ends h (16 * block) (16 * block + 8) 8)
      (ends h (n - 16) (n - 8) 8)
  else if n > 8 then ends h 0 (n - 8) 8
  else if n ≥ 4 then ends h 0 (n - 4) 4
  else if n ≥ 2 then h.twoWords (bytesAt bytes 0 2) (bytesAt bytes (n - 1) 1)
  else if n = 1 then ends h 0 0 1
  else h.twoWords 0 0

/-- Take the UTF-8 bytes of a text. -/
def text (h : Hasher) (s : String) : Hasher := h.bytes s.toUTF8

/-- The hash of the name of an argument, by which a dictionary of a function's
`**k` finds its value (#1917): FNV-1a on the UTF-8 bytes. -/
def ofKeyword (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

/-- Take a set whose elements have the hashes `hashes`: their exclusive or,
which no order changes, is one part. -/
def elements (h : Hasher) (hashes : List UInt64) : Hasher :=
  h.word (hashes.foldl (· ^^^ ·) 0)

end Hasher

end MojoGrimoire.Core
