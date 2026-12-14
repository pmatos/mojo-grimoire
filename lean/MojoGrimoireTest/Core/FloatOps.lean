import MojoGrimoire.Core.FloatOps

/-!
Direct arithmetic at the pin's exact and stored precisions (#1028).
Separate conversions, roundings and fused operations are checked on
the same input numbers.
-/

namespace MojoGrimoireTest.Core.FloatOps

open MojoGrimoire.Core

private def pzero := FloatNumber.finite 0
private def nzero := FloatNumber.negativeZero
private def pinf := FloatNumber.infinity false
private def ninf := FloatNumber.infinity true
private def nan := FloatNumber.nan

private def literal (op : FloatOp) (x y : Rat) : FloatNumber :=
  op.evalLiteral (.finite x) (.finite y)

private def stored (f : FloatFormat) (op : FloatOp) (x y : FloatNumber) : Option FloatNumber :=
  (op.evalStored? (ScalarFloat.round f x) (ScalarFloat.round f y)).map ScalarFloat.value

private def binary (f : FloatFormat) (op : FloatOp) (x y : Rat) : Option FloatNumber :=
  stored f op (.finite x) (.finite y)

-- A literal expression can cancel values outside even the Float64 range.
#guard literal .add (1/10) (2/10) == .finite (3/10)
#guard literal .mul (1/10) (2/10) == .finite (2/100)
#guard literal .sub (10^300 + 1) (10^300) == .finite 1
#guard literal .div (1/10^500) (1/10^500) == .finite 1
#guard literal .div (10^310) (10^310) == .finite 1
#guard literal .div 1 7 == .finite (1/7)
#guard literal .floorDiv 1 (1/7) == .finite 7 && literal .mod 1 (1/7) == pzero
#guard literal .floorDiv 1 (1/10 + 1/10^20) == .finite 9
#guard literal .mod 1 (1/10 + 1/10^20) == .finite (1/10 - 9/10^20)
#guard literal .floorDiv (-1/10^500) 3 == .finite (-1)
#guard literal .mod 1 (-3) == .finite (-2)
#guard literal .mod (-1) (-3) == .finite (-1)

#guard FloatOp.add.evalLiteral nzero nzero == pzero
#guard FloatOp.sub.evalLiteral nzero pzero == nzero
#guard FloatOp.sub.evalLiteral nzero nzero == pzero
#guard FloatOp.mul.evalLiteral nzero nzero == pzero
#guard FloatOp.mul.evalLiteral pzero (.finite (-3)) == nzero
#guard FloatOp.div.evalLiteral (.finite 1) ninf == nzero
#guard FloatOp.floorDiv.evalLiteral nzero (.finite 3) == nzero
#guard FloatOp.floorDiv.evalLiteral nzero (.finite (-3)) == pzero
#guard [pzero, nzero, pinf, ninf, nan, .finite 1, .finite (-1)].all fun x =>
  [FloatOp.div, .floorDiv, .mod].all fun op =>
    op.evalLiteral x pzero == nan && op.evalLiteral x nzero == nan

#guard FloatOp.add.evalLiteral pinf ninf == nan
#guard FloatOp.sub.evalLiteral pinf ninf == pinf
#guard FloatOp.sub.evalLiteral ninf ninf == nan
#guard FloatOp.mul.evalLiteral ninf (.finite (-1)) == pinf
#guard FloatOp.mul.evalLiteral pinf nzero == nan
#guard FloatOp.div.evalLiteral ninf ninf == nan
#guard FloatOp.div.evalLiteral ninf (.finite 3) == ninf
#guard FloatOp.mod.evalLiteral (.finite 3) pinf == nan
#guard FloatOp.mod.evalLiteral pinf (.finite 3) == nan

#guard (FloatNumber.finite (-11/4)).floor == .finite (-3)
#guard (FloatNumber.finite (-11/4)).trunc == .finite (-2)
#guard (FloatNumber.finite (-1/4)).trunc == nzero
#guard [pzero, nzero, pinf, ninf, nan, .finite (-13)].all fun x =>
  x.floor == x && x.trunc == x

-- Materialized operands and results use the stored precision.
#guard binary .float64 .add (1/10) (2/10) ==
  some (ScalarFloat.ofBits .float64 0x3fd3333333333334).value
#guard binary .float16 .add 1 (4883/10^7) == some (.finite 1)
#guard binary .float32 .sub (2^24 + 1) (2^24) == some pzero
#guard binary .float16 .mul 65504 2 == some pinf
#guard binary .float16 .mod 1 (1/2^24) == some ninf
#guard binary .float16 .floorDiv (-1/2^24) 2 == some nzero
#guard binary .float16 .floorDiv (-3/2^24) 2 == some (.finite (-1))

#guard FloatFormat.all.all fun f =>
  let gap : Rat := 1 / f.hiddenBit
  binary f .add 1 (gap/2) == some (.finite 1) &&
  binary f .add (1 + gap) (gap/2) == some (.finite (1 + 2*gap)) &&
  binary f .div 1 0 == some (if f.hasInfinity then pinf else nan) &&
  binary f .floorDiv (-1) 0 == some (if f.hasInfinity then ninf else nan) &&
  binary f .mod 1 0 == some nan &&
  binary f .div 0 0 == some nan

#guard [FloatFormat.float64, .float32, .float16, .bfloat16, .e5m2].all fun f =>
  stored f .add nzero nzero == some nzero &&
  stored f .add pzero nzero == some pzero &&
  stored f .sub nzero pzero == some nzero &&
  stored f .div (.finite 1) nzero == some ninf &&
  stored f .floorDiv nzero (.finite 2) == some nzero &&
  stored f .div (.finite (-2)) pinf == some nzero &&
  stored f .mod nzero (.finite 2) == some pzero &&
  stored f .mod (.finite 2) pinf == some nan

#guard [FloatFormat.float64, .float32, .float16, .bfloat16].all fun f =>
  binary f .floorDiv (11/2) (-2) == some (.finite (-3)) &&
  binary f .mod (11/2) (-2) == some (.finite (-1/2)) &&
  binary f .mod (-11/2) 2 == some (.finite (1/2)) &&
  binary f .mod (-11/2) (-2) == some (.finite (-3/2)) &&
  binary f .mod (-4) 2 == some pzero &&
  binary f .mod 4 (-2) == some pzero

-- The multiply in remainder can round separately or be fused with
-- subtraction. These guards exercise the primitives independently.
private def fused (f : FloatFormat) : Option FloatNumber :=
  ((ScalarFloat.ofInt f 1).fusedMod? (ScalarFloat.ofDecimal f false 1 (-1))).map ScalarFloat.value

#guard binary .float64 .mod 1 (1/10) == some pzero
#guard fused .float64 == some (.finite (-1/2^54))
#guard binary .float32 .mod 1 (1/10) == some pzero
#guard fused .float32 == some (.finite (-1/2^26))
#guard fused .float16 == none
#guard FloatOp.add.evalStored? (ScalarFloat.ofInt .float64 1) (ScalarFloat.ofInt .float32 1) ==
  none

-- The byte operation on widened operands saturates on conversion back.
#guard [FloatFormat.e4m3fn, .e4m3fnuz, .e5m2, .e5m2fnuz].all fun f =>
  let x := ScalarFloat.ofBits f f.maxFinite
  let y := ScalarFloat.ofInt f 2
  let z := ScalarFloat.ofInt f 0
  let overflow := if f.hasInfinity then pinf else nan
  (FloatOp.mul.evalStored? x y).map ScalarFloat.value == some overflow &&
  FloatOp.mul.evalRuntimeByte? x y == some x &&
  FloatOp.div.evalRuntimeByte? y z == some x &&
  FloatOp.add.evalRuntimeByte? x x == some x &&
  FloatOp.sub.evalRuntimeByte? x (x.unary true) == some x &&
  FloatOp.floorDiv.evalRuntimeByte? x y == none && FloatOp.mod.evalRuntimeByte? x y == none

-- Compare every byte, including NaNs, with the explicit wider operation.
#guard [FloatFormat.e4m3fn, .e4m3fnuz, .e5m2, .e5m2fnuz].all fun f =>
  (List.range 256).all fun bits =>
    let x := ScalarFloat.ofBits f bits
    let wider := x.cast .float32
    let square := FloatOp.mul.evalStored? wider wider
    x.runtimeByteUnary? false == some x &&
    x.runtimeByteUnary? true == some ((wider.unary true).cast f) &&
    FloatOp.mul.evalRuntimeByte? x x == square.map (·.cast f)

#guard (ScalarFloat.ofBits .e5m2 0x7c).runtimeByteUnary? false ==
  some (ScalarFloat.ofBits .e5m2 0x7c)
#guard (ScalarFloat.ofBits .e5m2 0x7c).runtimeByteUnary? true ==
  some (ScalarFloat.ofBits .e5m2 0xfb)
#guard (ScalarFloat.ofInt .float32 1).runtimeByteUnary? false == none
#guard FloatOp.add.evalRuntimeByte? (ScalarFloat.ofInt .e5m2 1) (ScalarFloat.ofInt .e4m3fn 1) ==
  none

-- A run-time BFloat16 result can flush a subnormal at the Float32
-- conversion, while direct rounding keeps the same magnitude.
private def runtimeBF (op : FloatOp) (x y : ScalarFloat) : Option FloatNumber :=
  (op.evalRuntimeBFloat16? x y).map ScalarFloat.value

private def least := ScalarFloat.ofBits .bfloat16 1
private def one := ScalarFloat.ofInt .bfloat16 1
private def two := ScalarFloat.ofInt .bfloat16 2
private def tenth := ScalarFloat.ofDecimal .bfloat16 false 1 (-1)

#guard runtimeBF .add least least == some pzero
#guard runtimeBF .sub least (ScalarFloat.ofBits .bfloat16 2) == some nzero
#guard runtimeBF .mul least two == some pzero
#guard runtimeBF .div least one == some pzero
#guard runtimeBF .floorDiv least (one.unary true) == some nzero
#guard runtimeBF .mod least one == some pzero
#guard runtimeBF .mod one tenth == some (.finite (-1/1024))
#guard (FloatOp.add.evalStored? least least) == some (ScalarFloat.ofBits .bfloat16 2)
#guard (FloatOp.floorDiv.evalStored? least (one.unary true)) == some (one.unary true)
#guard (FloatOp.mod.evalStored? one tenth).map ScalarFloat.value == some pzero
#guard runtimeBF .sub one (ScalarFloat.ofInt .float16 1) == none
#guard runtimeBF .add (ScalarFloat.ofInt .float16 1) (ScalarFloat.ofInt .float16 2) == none

end MojoGrimoireTest.Core.FloatOps
