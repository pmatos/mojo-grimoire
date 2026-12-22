import MojoGrimoire.Core.Number
import MojoGrimoire.Core.Range

/-!
The number types by their names, the conversion of exact numbers and
of numbers of other types, and which divisions the running program settles
(#1331, #1028).
-/

namespace MojoGrimoireTest.Core.Number

open MojoGrimoire.Core

private def types : List NumTy := NumTy.all

private def integral : List NumTy := .bool :: IntKind.all.map .int

-- Each type is found again by its internal key and by its `DType` field.
#guard types.length == 25
#guard types.all fun t => NumTy.ofKey? t.key == some t
#guard IntKind.all.all fun k => NumTy.ofDType? k.name.toLower == some (.int k)
#guard NumTy.ofDType? "bool" == some .bool
#guard NumTy.ofDType? "float32" == some (.float .float32)
#guard NumTy.ofDType? "float4_e2m1fn" == some (.special .e2m1fn)
#guard NumTy.ofDType? "Float32" == none
#guard types.all fun t => t.isInt || t.isFloat || t == .bool

-- `Byte` is a name of the prelude alone, and `Bool` is no number type.
#guard NumTy.ofPrelude? "Byte" == some (.int .uint8)
#guard NumTy.ofName? "Byte" == none
#guard NumTy.ofPrelude? "Bool" == none

#guard NumTy.simdName (.int .uint8) == "SIMD[DType.uint8, 1]"
#guard NumTy.simdName .bool == "SIMD[DType.bool, 1]"
#guard NumTy.simdName (.float .bfloat16) == "SIMD[DType.bfloat16, 1]"

private def shown (t : NumTy) (n : Int) : Option String := (Number.ofInt t n).show?

private def cast? (t : NumTy) (n : Int) (u : NumTy) : Option Number := (Number.ofInt t n).cast? u

-- A value wraps to the width of its type, and any but zero is true.
#guard shown (.int .int8) 200 == some "-56"
#guard shown (.int .uint8) (-1) == some "255"
#guard shown (.int .int128) (2 ^ 127) == some (toString (-2 ^ 127 : Int))
#guard shown .bool 0 == some "False"
#guard shown .bool (-3) == some "True"
#guard types.all fun t => (Number.ofInt t 5).ty == t

-- A conversion takes the value, and a true scalar's is one.
#guard (cast? (.int .int8) (-1) (.int .uint16)).bind (·.toInt?) == some 65535
#guard (cast? .bool 7 (.int .int8)).bind (·.toInt?) == some 1
#guard (cast? (.int .uint8) 256 .bool).map (·.truth) == some false
#guard integral.all fun t => integral.all fun u => (cast? t 1 u) == some (.ofInt u 1)

-- A floating-point value rounds, and converts back when it fits.
#guard shown (.float .float32) 16777217 == some "16777216.0"
#guard (cast? (.float .float64) (-129) (.int .int8)) == none
#guard (cast? (.float .float64) (-128) (.int .int8)).bind (·.toInt?) == some (-128)
#guard shown (.special .e2m1fn) 1 == none

private def literal (q : Rat) : Number := .literal (.finite q)

-- A literal is exact until a type is given, and `Float64` without one.
#guard (literal (1 / 10)).ty == .float .float64
#guard (literal (1 / 10)).show? == some "0.1"
#guard (literal (1 / 10)).settled != literal (1 / 10)
#guard (literal (27 / 10)).cast? (.int .int8) == some (.ofInt (.int .int8) 2)
#guard integral.all fun t => (Number.ofLiteral? t (.finite 1)).isNone
#guard types.all fun t => !t.isFloat || (Number.ofLiteral? t (.finite 1)).map (·.ty) == some t
#guard (literal 0).truth == false && (literal (-1 / 2)).truth

private def settled (d : IntDivision) (k : IntKind) (x y : Int) : Bool :=
  d.settled (.ofInt k x) (.ofInt k y)

private def least (k : IntKind) : Int := k.bounds.lower

private def signed : List IntKind := IntKind.all.filter (·.signed)

-- The least value by -1: the quotient is settled at every width but 64
-- bits, the remainder only above 64, and `/` at none.
#guard signed.all fun k => settled .floor k (least k) (-1) == (k.width != 64)
#guard signed.all fun k => settled .remainder k (least k) (-1) == (64 < k.width)
#guard signed.all fun k => !settled .truncated k (least k) (-1)

-- An unsigned type has no -1, and zero divides but under `/`.
#guard settled .floor .uint64 0 (-1)
#guard IntKind.all.all fun k => settled .floor k 1 0 && settled .remainder k 1 0
#guard IntKind.all.all fun k => !settled .truncated k 1 0
#guard IntKind.all.all fun k => settled .truncated k 7 2

end MojoGrimoireTest.Core.Number
