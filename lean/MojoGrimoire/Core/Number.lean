import MojoGrimoire.Core.IntegerOps

/-!
The number types and their values (#1331): the integers of each width and
the one-lane `SIMD` of `DType.bool`, which is no `Bool`. Mojo's `Int` is
the integer of kind `int`, a scalar like the others. An integer literal
has no type here: it stays exact until it is given one (`Number.ofInt`).

A division at the signed minimum by minus one has the wrapped result on
constants, and on values of the running program for the widths where it
does not depend on how the program is built. Elsewhere, and for a division
that truncates by zero, evaluating it is outside the subset
(`IntDivision.settled`).
-/

namespace MojoGrimoire.Core

/-- The types of numbers: an integer kind, or the scalar of `DType.bool`. -/
inductive NumTy where
  | int (kind : IntKind)
  | bool
  deriving DecidableEq, Repr

/-- The type as a program writes it. -/
def NumTy.name : NumTy → String
  | .int k => k.name
  | .bool => "Scalar[DType.bool]"

/-- The number type whose name is the identifier `name`. -/
def NumTy.ofName? (name : String) : Option NumTy := (IntKind.ofName? name).map .int

/-- The number type that the prelude's name `name` denotes: `Byte` is
another name of `UInt8`. -/
def NumTy.ofPrelude? (name : String) : Option NumTy :=
  if name == "Byte" then some (.int .uint8) else ofName? name

/-- A name of the type for use inside an internal name, where it keeps
clear of brackets and of every identifier but its own. -/
def NumTy.key : NumTy → String
  | .int k => k.name
  | .bool => "DType.bool"

/-- The number type whose `key` is `s`. -/
def NumTy.ofKey? (s : String) : Option NumTy :=
  if s == NumTy.bool.key then some .bool else (IntKind.ofName? s).map .int

/-- The type of `Scalar[DType.field]`. -/
def NumTy.ofDType? (field : String) : Option NumTy :=
  if field == "bool" then some .bool else (IntKind.ofDType? field).map .int

/-- The type as its reflected name writes it. -/
def NumTy.simdName : NumTy → String
  | .int k => s!"SIMD[DType.{k.name.toLower}, 1]"
  | .bool => "SIMD[DType.bool, 1]"

/-- A value of a number type. -/
inductive Number where
  | int (value : ScalarInt)
  | bool (value : Bool)
  deriving DecidableEq, Repr

/-- The type of a number. -/
def Number.ty : Number → NumTy
  | .int x => .int x.kind
  | .bool _ => .bool

/-- The number of type `t` that the exact integer `n` becomes, wrapped to
its width. Any integer but zero is a true `DType.bool` scalar. -/
def Number.ofInt (t : NumTy) (n : Int) : Number :=
  match t with
  | .int k => .int (.ofInt k n)
  | .bool => .bool (n != 0)

/-- The exact value of a number, where true is one. -/
def Number.toInt : Number → Int
  | .int x => x.toInt
  | .bool b => b.toNat

/-- The explicit conversion to `t`. -/
def Number.cast (x : Number) (t : NumTy) : Number := .ofInt t x.toInt

/-- Whether a number is not zero. -/
def Number.truth (x : Number) : Bool := x.toInt != 0

/-- A number as `print` writes it. -/
def Number.show : Number → String
  | .int x => toString x.toInt
  | .bool b => if b then "True" else "False"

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
