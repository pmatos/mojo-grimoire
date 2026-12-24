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

/-- The start of the name of a number type that is a parameter. A name of this
form is free for it, as `f__v1` is for an instance of `f`. -/
def numberParamMark : String := "Number__p"

/-- The distinct integer types, including the two machine-sized types. The
type `param i` stands for a number type that is a parameter, where a
declaration is checked for all of them (#2052). -/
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
  | param (i : Nat)
  deriving DecidableEq, Repr

/-- Width of one lane in bits. -/
def IntKind.width : IntKind → Nat
  | .int8 | .uint8 => 8
  | .int16 | .uint16 => 16
  | .int32 | .uint32 => 32
  | .int64 | .uint64 | .int | .uint => 64
  | .int128 | .uint128 => 128
  | .int256 | .uint256 | .param _ => 256

/-- Whether the most significant bit carries a negative weight. -/
def IntKind.signed : IntKind → Bool
  | .int | .int8 | .int16 | .int32 | .int64 | .int128 | .int256 | .param _ => true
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
  | .param i => s!"{numberParamMark}{i}"

/-- The integer types that have a scalar spelling. -/
def IntKind.all : List IntKind :=
  [.int, .uint, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64,
    .int128, .uint128, .int256, .uint256]

/-- Whether the type is a parameter. -/
def IntKind.isParam (k : IntKind) : Bool := k matches .param _

/-- The integer type named by an identifier such as `UInt8`, or by the name
of a parameter. -/
def IntKind.ofName? (name : String) : Option IntKind :=
  if name.startsWith numberParamMark then (name.drop numberParamMark.length).toNat?.map .param else all.find? (·.name == name)

/-- The integer type of `Scalar[DType.field]` or `SIMD[DType.field, lanes]`
when there is exactly one lane. The field is the short name in lower case. -/
def IntKind.ofDType? (field : String) (lanes : Nat := 1) : Option IntKind :=
  let fields := all.map fun k => (k.name.toLower, k)
  let index := (field.dropPrefix? numberParamMark.toLower).bind (·.toNat?)
  if lanes != 1 then none else (index.map .param) <|> fields.lookup field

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

end MojoGrimoire.Core
