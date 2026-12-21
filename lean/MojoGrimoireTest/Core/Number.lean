import MojoGrimoire.Core.Number
import MojoGrimoire.Core.Range

/-!
The number types by their names, the conversion of exact integers and
of numbers of other types, and which divisions the running program settles
(#1331).
-/

namespace MojoGrimoireTest.Core.Number

open MojoGrimoire.Core

private def types : List NumTy := .bool :: IntKind.all.map .int

-- Each type is found again by its internal key and by its `DType` field.
#guard types.length == 15
#guard types.all fun t => NumTy.ofKey? t.key == some t
#guard IntKind.all.all fun k => NumTy.ofDType? k.name.toLower == some (.int k)
#guard NumTy.ofDType? "bool" == some .bool
#guard NumTy.ofDType? "float32" == none

-- `Byte` is a name of the prelude alone, and `Bool` is no number type.
#guard NumTy.ofPrelude? "Byte" == some (.int .uint8)
#guard NumTy.ofName? "Byte" == none
#guard NumTy.ofPrelude? "Bool" == none

#guard NumTy.simdName (.int .uint8) == "SIMD[DType.uint8, 1]"
#guard NumTy.simdName .bool == "SIMD[DType.bool, 1]"

private def shown (t : NumTy) (n : Int) : String := (Number.ofInt t n).show

-- A value wraps to the width of its type, and any but zero is true.
#guard shown (.int .int8) 200 == "-56"
#guard shown (.int .uint8) (-1) == "255"
#guard shown (.int .int128) (2 ^ 127) == toString (-2 ^ 127 : Int)
#guard shown .bool 0 == "False"
#guard shown .bool (-3) == "True"
#guard types.all fun t => (Number.ofInt t 5).ty == t

-- A conversion takes the value, and a true scalar's is one.
#guard ((Number.ofInt (.int .int8) (-1)).cast (.int .uint16)).toInt == 65535
#guard ((Number.ofInt .bool 7).cast (.int .int8)).toInt == 1
#guard ((Number.ofInt (.int .uint8) 256).cast .bool).truth == false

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
