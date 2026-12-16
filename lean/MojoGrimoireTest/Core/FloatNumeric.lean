import MojoGrimoire.Core.FloatNumeric

/-!
Sign, truth and comparison on ordinary floating-point values (#1028).
The equality of encodings is intentionally different from numeric equality.
-/

namespace MojoGrimoireTest.Core.FloatNumeric

open MojoGrimoire.Core

private def pzero := FloatNumber.finite 0
private def nzero := FloatNumber.negativeZero
private def pinf := FloatNumber.infinity false
private def ninf := FloatNumber.infinity true
private def nan := FloatNumber.nan

#guard !nzero.isNaN && nzero.isNegativeZero
#guard nan.isNaN && !nan.isNegativeZero
#guard [pzero, pinf, ninf, .finite (3/2), .finite (-3/2)].all fun x =>
  !x.isNaN && !x.isNegativeZero
#guard !pzero.negative && nzero.negative && ninf.negative && !pinf.negative
#guard !pzero.toBool && !nzero.toBool && nan.toBool && pinf.toBool && ninf.toBool
#guard pzero.neg == nzero && nzero.neg == pzero && nan.neg == nan
#guard pinf.neg == ninf && ninf.neg == pinf
#guard (FloatNumber.finite (-5/2)).neg == .finite (5/2)

-- A condition uses the exact literal. Unary plus and the explicit Bool
-- conversion first give it the default precision.
private def tiny := FloatNumber.finite (1 / 10^500)
#guard !pzero.literalBool && !nzero.literalBool
#guard nan.literalBool && pinf.literalBool && ninf.literalBool
#guard [tiny, tiny.neg].all fun x =>
  x.toBool && !x.isNaN && !x.isNegativeZero && !x.literalBool
#guard tiny.literalPlus.format == .float64 && tiny.literalPlus.value == pzero
#guard tiny.neg.literalPlus.value == nzero
#guard (FloatNumber.finite (1 / 10^323)).literalBool
#guard !(FloatNumber.finite (1 / 10^324)).literalBool
private def least := FloatNumber.finite (4 / 10^324)
#guard least.literalBool && least.neg.literalBool
#guard least.literalPlus.bits.toNat == 1
#guard least.neg.literalPlus.bits.toNat == 0x8000000000000001
#guard [FloatNumber.finite (10^310), .finite (-(10^310))].all fun x =>
  x.toBool && !x.isNaN && !x.isNegativeZero && x.literalBool
#guard (FloatNumber.finite (10^310)).literalPlus.value == pinf
#guard FloatCmp.lt.eval pzero tiny
#guard FloatCmp.lt.eval (FloatNumber.finite (10^310)) pinf

private def six (x y : FloatNumber) : List Bool :=
  [FloatCmp.eq, .ne, .lt, .le, .gt, .ge].map fun op => op.eval x y

#guard six nzero pzero == [true, false, false, true, false, true]
#guard six pinf pinf == [true, false, false, true, false, true]
#guard six ninf (.finite (-99)) == [false, true, true, true, false, false]
#guard six (.finite 2) (.finite 1) == [false, true, false, false, true, true]
#guard six pinf ninf == [false, true, false, false, true, true]
#guard [pzero, nzero, pinf, ninf, .finite 1, .finite (-1), nan].all fun x =>
  let unordered := [false, true, false, false, false, false]
  six x nan == unordered && six nan x == unordered

#guard FloatFormat.all.all fun f =>
  let x := ScalarFloat.ofBits f 0
  let y := ScalarFloat.ofBits f f.signBit
  x.unary false == x && y.unary false == y &&
  x.unary true == (if f.unsignedZero then x else y) &&
  y.unary true == (if f.unsignedZero then y else x) &&
  FloatCmp.eq.evalStored? x y == some (!f.unsignedZero) &&
  FloatCmp.ne.evalStored? x y == some f.unsignedZero

#guard ((ScalarFloat.ofBits .float64 0x7ff0000000000001).unary true).bits.toNat ==
  0xfff0000000000001
#guard ((ScalarFloat.ofBits .e5m2 0x7c).unary true).value == ninf
#guard FloatCmp.eq.evalStored? (ScalarFloat.ofInt .float16 1) (ScalarFloat.ofInt .float32 1) ==
  none
#guard FloatCmp.le.evalStored? (ScalarFloat.ofBits .float16 0x7e01)
  (ScalarFloat.ofBits .float16 0x7e01) == some false

end MojoGrimoireTest.Core.FloatNumeric
