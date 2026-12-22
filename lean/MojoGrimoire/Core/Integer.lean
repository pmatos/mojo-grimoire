/-!
The scalar integer types on the pinned x86-64 target (#1331). The kind
is part of every value because `Int` and `Int64` have the same bits but
different types, as do `UInt` and `UInt64`. Each value holds exactly its
kind's number of bits. Reading a value as a mathematical integer and
then taking the destination's low bits handles both widening and
narrowing, including integer conversions to and from `Int`.

Conversion from text (#238) instead reports an error on overflow. To
check the spacing rule on the pinned Mojo, try `Int(c + "7" + c)` for a
one-character string `c` formed from each Unicode scalar. The result is
7 for precisely nine characters. To check the order of errors, compare
`Int("922337203685477581x")` with `Int("922337203685477581 x")` in a
handler. Only the former reports overflow.
-/

namespace MojoGrimoire.Core

/-- The distinct integer types, including the two machine-sized types. -/
inductive IntKind where
  | int
  | uint
  | int8
  | uint8
  | int16
  | uint16
  | int32
  | uint32
  | int64
  | uint64
  | int128
  | uint128
  | int256
  | uint256
  deriving DecidableEq, Repr

/-- Width of one lane in bits. -/
def IntKind.width : IntKind → Nat
  | .int8 | .uint8 => 8
  | .int16 | .uint16 => 16
  | .int32 | .uint32 => 32
  | .int64 | .uint64 | .int | .uint => 64
  | .int128 | .uint128 => 128
  | .int256 | .uint256 => 256

/-- Whether the most significant bit carries a negative weight. -/
def IntKind.signed : IntKind → Bool
  | .int | .int8 | .int16 | .int32 | .int64 | .int128 | .int256 => true
  | .uint | .uint8 | .uint16 | .uint32 | .uint64 | .uint128 | .uint256 => false

/-- The short name of the type. -/
def IntKind.name : IntKind → String
  | .int => "Int"
  | .uint => "UInt"
  | .int8 => "Int8"
  | .uint8 => "UInt8"
  | .int16 => "Int16"
  | .uint16 => "UInt16"
  | .int32 => "Int32"
  | .uint32 => "UInt32"
  | .int64 => "Int64"
  | .uint64 => "UInt64"
  | .int128 => "Int128"
  | .uint128 => "UInt128"
  | .int256 => "Int256"
  | .uint256 => "UInt256"

/-- The integer types that have a scalar spelling. -/
def IntKind.all : List IntKind :=
  [.int, .uint, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64,
    .int128, .uint128, .int256, .uint256]

/-- The integer type named by an identifier such as `UInt8`. -/
def IntKind.ofName? (name : String) : Option IntKind :=
  all.find? (·.name == name)

/-- The integer type of `Scalar[DType.field]` or `SIMD[DType.field, lanes]`
when there is exactly one lane. The field is the short name in lower case. -/
def IntKind.ofDType? (field : String) (lanes : Nat := 1) : Option IntKind :=
  let fields := all.map fun k => (k.name.toLower, k)
  if lanes == 1 then fields.lookup field else none

/-- An integer scalar, with the width of its bits fixed by its type. -/
structure ScalarInt where
  kind : IntKind
  bits : BitVec kind.width
  deriving DecidableEq, Repr

/-- Form a scalar from an exact integer, wrapping modulo two to its width. -/
def ScalarInt.ofInt (k : IntKind) (n : Int) : ScalarInt :=
  ⟨k, BitVec.ofInt k.width n⟩

/-- The exact mathematical value, including the full range of `UInt64`.
Conversion to Mojo's `Int` is a separate operation, `cast .int`. -/
def ScalarInt.toInt (x : ScalarInt) : Int :=
  if x.kind.signed then x.bits.toInt else Int.ofNat x.bits.toNat

/-- The explicit conversion to `k`. Widening extends the sign of a signed
source and fills the high bits with zeros for an unsigned one. -/
def ScalarInt.cast (x : ScalarInt) (k : IntKind) : ScalarInt :=
  ofInt k x.toInt

/-- Convert decimal text to Mojo's signed `Int`. Errors quote the entire
input, even the spaces around the number. The spacing characters include
the three ASCII separators U+001C through U+001E, but exclude U+001F. -/
def intOfString (text : String) : Except String Int := do
  let space (c : Char) :=
    c == ' ' || ('\t' ≤ c && c ≤ '\r') || ('\x1c' ≤ c && c ≤ '\x1e')
  let message (overflow : Bool) :=
    let reason := s!"String is not convertible to integer with base 10: '{text}'"
    if overflow then reason ++ " String expresses an integer too large to store in Int."
    else reason
  let token := (text.dropWhile space).dropEndWhile space
  let negative := token.startsWith '-'
  let digits := if negative || token.startsWith '+' then token.drop 1 else token
  let halfRange : Nat := 2 ^ (IntKind.int.width - 1)
  let limit := if negative then halfRange else halfRange - 1
  -- Both signs share the cutoff because a power of two never ends in zero.
  let cutoff := halfRange / 10
  let mut magnitude := 0
  let mut needDigit := true
  for c in digits do
    -- Any non-space after a digit can trigger overflow before its own
    -- spelling is checked. An interior space is always a spelling error.
    if magnitude > cutoff && !space c then throw (message true)
    if c.isDigit then
      magnitude := magnitude * 10 + (c.toNat - '0'.toNat)
      if magnitude > limit then throw (message true)
      needDigit := false
    else if c == '_' && !needDigit then
      needDigit := true
    else throw (message false)
  if needDigit then throw (message false)
  return if negative then -(magnitude : Int) else magnitude

end MojoGrimoire.Core
