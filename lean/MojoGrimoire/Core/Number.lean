import MojoGrimoire.Core.IntegerOps
import MojoGrimoire.Core.FloatPrint
import MojoGrimoire.Core.FloatSpecial

/-!
The number types and their values: the integers of each width (#1331), the
one-lane `SIMD` of `DType.bool`, which is no `Bool`, and the floating-point
formats, with the two special ones (#1028). Mojo's `Int` is the integer of
kind `int`, a scalar like the others. An integer literal has no type here:
it stays exact until it is given one (`Number.ofInt`). So does a float
literal, but it is among the numbers, as `Number.literal`: where nothing
gives it a type, it is the nearest `Float64` (`Number.settled`).

A division at the signed minimum by minus one has the wrapped result on
constants, and on values of the running program for the widths where it
does not depend on how the program is built. Elsewhere, and for a division
that truncates by zero, evaluating it is outside the subset
(`IntDivision.settled`).
-/

namespace MojoGrimoire.Core

/-- The types of numbers: an integer kind, the scalar of `DType.bool`, or a
floating-point format. -/
inductive NumTy where
  | int (kind : IntKind)
  | bool
  | float (format : FloatFormat)
  | special (format : SpecialFloatFormat)
  deriving DecidableEq, Repr

/-- Every number type. -/
def NumTy.all : List NumTy :=
  .bool :: IntKind.all.map .int ++ FloatFormat.all.map .float ++ SpecialFloatFormat.all.map .special

/-- The type as a program writes it. -/
def NumTy.name : NumTy → String
  | .int k => k.name
  | .bool => "Scalar[DType.bool]"
  | .float f => f.name
  | .special f => f.name

/-- The number type whose name is the identifier `name`. -/
def NumTy.ofName? (name : String) : Option NumTy :=
  (IntKind.ofName? name).map .int <|> (FloatFormat.ofName? name).map .float <|>
    (SpecialFloatFormat.ofName? name).map .special

/-- The number type that the prelude's name `name` denotes: `Byte` is
another name of `UInt8`. -/
def NumTy.ofPrelude? (name : String) : Option NumTy :=
  if name == "Byte" then some (.int .uint8) else ofName? name

/-- The type that the type turns into once a program is checked, which a program can
write (`IntKind.settled`). -/
def NumTy.settled : NumTy → NumTy
  | .int k => .int k.settled
  | t => t

/-- A name of the type for use inside an internal name, where it keeps
clear of brackets and of every identifier but its own. -/
def NumTy.key : NumTy → String
  | .bool => "DType.bool"
  | t => t.name

/-- The number type whose `key` is `s`. -/
def NumTy.ofKey? (s : String) : Option NumTy :=
  if s == NumTy.bool.key then some .bool else ofName? s

/-- The type of `Scalar[DType.field]`. -/
def NumTy.ofDType? (field : String) : Option NumTy :=
  if field == "bool" then some .bool
  else (IntKind.ofDType? field).map .int <|> (FloatFormat.ofDType? field).map .float <|>
    (SpecialFloatFormat.ofDType? field).map .special

/-- The name of the type among the members of `DType`. -/
def NumTy.dtypeName : NumTy → String
  | .bool => "bool"
  | t => t.name.toLower

/-- The type as its reflected name writes it. -/
def NumTy.simdName (t : NumTy) : String := s!"SIMD[DType.{t.settled.dtypeName}, 1]"

/-- Whether the type is an integer type. -/
def NumTy.isInt (t : NumTy) : Bool := t matches .int _

/-- Whether the type is a floating-point type, special or not. -/
def NumTy.isFloat (t : NumTy) : Bool := t matches .float _ | .special _

/-- A value of a number type, or the exact number of a float literal. -/
inductive Number where
  | int (value : ScalarInt)
  | bool (value : Bool)
  | float (value : ScalarFloat)
  | special (value : SpecialFloat)
  | literal (value : FloatNumber)
  deriving DecidableEq, Repr

/-- The type of a number. A literal's is the one it has where nothing gives
it another. -/
def Number.ty : Number → NumTy
  | .int x => .int x.kind
  | .bool _ => .bool
  | .float x => .float x.format
  | .special x => .special x.format
  | .literal _ => .float .float64

/-- The number of type `t` that the exact integer `n` becomes: wrapped to
the width of an integer type, and rounded to a floating-point one. Any
integer but zero is a true `DType.bool` scalar. -/
def Number.ofInt (t : NumTy) (n : Int) : Number :=
  match t with
  | .int k => .int (.ofInt k n)
  | .bool => .bool (n != 0)
  | .float f => .float (.ofIntLiteral f n)
  | .special f => .special (.ofIntLiteral f n)

/-- The number of the floating-point type `t` that the float literal `x`
becomes. No other type has one, but for a parameter, which may be such a
type: no program runs with its value. -/
def Number.ofLiteral? (t : NumTy) (x : FloatNumber) : Option Number :=
  match t with
  | .float f => some (.float (.ofLiteral f x))
  | .special .e2m1fn => some <| .special <| match x with
    | .finite q => .roundFour x.negative q (literal := true)
    | _ => .roundFour x.negative 0
  | .special .e8m0fnu => some (.special (.ofFloat .e8m0fnu (.ofLiteral .float32 x)))
  | .int k => if k.isParam then some (.ofInt t 0) else none
  | .bool => none

/-- The number as a value of its type: a literal becomes a `Float64`. -/
def Number.settled : Number → Number
  | .literal x => .float (.ofLiteral .float64 x)
  | x => x

/-- The exact value of a number, where true is one. -/
def Number.value : Number → FloatNumber
  | .int x => .finite x.toInt
  | .bool b => .finite b.toNat
  | .float x => x.value
  | .special x => x.value
  | .literal x => x

/-- The integer that an integer or a boolean scalar is. -/
def Number.toInt? : Number → Option Int
  | .int x => some x.toInt
  | .bool b => some b.toNat
  | _ => none

/-- The explicit conversion of a value to `t`. A floating-point number
converted to an integer type is truncated, and one that then does not fit
the type, or is no finite number, has no result here. -/
def Number.cast? (x : Number) (t : NumTy) : Option Number :=
  match x.settled, t with
  | .int x, .float f => some (.float (.ofInt f x.toInt))
  | .int x, .special f => some (.special (.ofInt f x))
  | .int x, t => some (.ofInt t x.toInt)
  | .bool b, t => some (.ofInt t b.toNat)
  | x, .bool => some (.bool x.value.toBool)
  | x, .int k => do
    let n ← x.value.truncate?
    let y := ScalarInt.ofInt k n
    guard (y.toInt == n)
    return .int y
  | .float x, .float f => some (.float (x.cast f))
  | .float x, .special f => some (.special (.ofFloat f x))
  | .special x, .float f => some (.float (x.cast f))
  | .special x, .special f => some (.special (if x.format == f then x else .ofFloat f (x.cast .float32)))
  | .literal _, _ => none

/-- Whether a number is true: any but zero, a NaN included. -/
def Number.truth (x : Number) : Bool := x.value.toBool

/-- A number as `print` writes it, but for the four-bit format, which it
cannot write. -/
def Number.show? (x : Number) : Option String :=
  match x.settled with
  | .int x => some (toString x.toInt)
  | .bool b => some (if b then "True" else "False")
  | .float x => some x.render
  | .special x => x.render?
  | .literal _ => none

/-- The three operations that divide integers. `truncated` is `/`, which
rounds toward zero. -/
inductive IntDivision where
  | floor
  | remainder
  | truncated
  deriving DecidableEq, Repr

/-- Whether the running program's division of `x` by `y` has one result
however the program is built. The quotient of a division at the signed
minimum by minus one does at every width but 64 bits, and the remainder
only above 64. Division that truncates by zero never does. -/
def IntDivision.settled (d : IntDivision) (x y : ScalarInt) : Bool :=
  let width := x.kind.width
  let overflows := x.kind.signed && x.toInt == -2 ^ (width - 1) && y.toInt == -1
  match d with
  | .floor => !(overflows && width == 64)
  | .remainder => !(overflows && width ≤ 64)
  | .truncated => !overflows && y.toInt != 0

end MojoGrimoire.Core
