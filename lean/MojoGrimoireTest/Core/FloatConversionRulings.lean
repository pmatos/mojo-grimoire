import MojoGrimoire.Core.FloatOps
import MojoGrimoire.Core.FloatPrint

/-!
Numerical controls for the provisional conversion and remainder
rulings of #1028. Compare the direct operations with the observed
alternatives on the same operands on Mojo 1.4.0.dev2026121305.
-/

namespace MojoGrimoireTest.Core.FloatConversionRulings

open MojoGrimoire.Core

-- D-0030. At each of two neighbouring BFloat16 midpoints, try the
-- midpoint and one Float64 step on either side. Each group becomes
-- one Float32 value when stored. The local nested cast at the first
-- upper neighbour agrees with the direct result.
private def nearTie (coefficient midpoint32 direct stored : Nat) : Bool :=
  [false, true].all fun negative =>
    let x := ScalarFloat.ofDecimal .float64 negative coefficient (-16)
    let y := x.cast .float32
    let expectedStored := FloatFormat.bfloat16.pack negative stored
    y == FloatFormat.float32.pack negative midpoint32 &&
    x.cast .bfloat16 == FloatFormat.bfloat16.pack negative direct &&
    y.cast .bfloat16 == expectedStored &&
    x.runtimeBFloat16 == expectedStored

#guard nearTie 10039062499999998 0x3f808000 0x3f80 0x3f80
#guard nearTie 10039062500000000 0x3f808000 0x3f80 0x3f80
#guard nearTie 10039062500000002 0x3f808000 0x3f81 0x3f80
#guard nearTie 10117187499999998 0x3f818000 0x3f81 0x3f82
#guard nearTie 10117187500000000 0x3f818000 0x3f82 0x3f82
#guard nearTie 10117187500000002 0x3f818000 0x3f82 0x3f82

-- Reconstruct the operands printed by the loops. The direct rule
-- applies to local values, arguments and these products alike.
private def loopCast (base : ScalarFloat) (i : Int) (input direct observed : Nat) : Bool :=
  let operand := FloatOp.mul.evalStored? (ScalarFloat.ofIntLiteral base.format i) base
  let x := ScalarFloat.ofBits base.format input
  operand == some x && [false, true].all fun negative =>
    let signed := x.unary negative
    signed.cast .bfloat16 == FloatFormat.bfloat16.pack negative direct &&
    signed.runtimeBFloat16 == FloatFormat.bfloat16.pack negative observed

private def above := ScalarFloat.ofDecimal .float64 false 10039062500000002 (-16)
#guard loopCast above 1 0x3ff0100000000001 0x3f81 0x3f80
#guard loopCast above 2 0x4000100000000001 0x4001 0x4000
#guard loopCast above 3 0x4008180000000002 0x4041 0x4041

-- The Float32 products round to nonzero BFloat16 subnormals.
private def tiny := ScalarFloat.ofDecimal .float32 false 2890493 (-45)
#guard loopCast tiny 1 0x1f7985 0x001f 0
#guard loopCast tiny 2 0x3ef30a 0x003f 0
#guard loopCast tiny 3 0x5e6c8f 0x005e 0
#guard (tiny.cast .bfloat16).render == "2.8469e-39"
#guard ((tiny.unary true).cast .bfloat16).render == "-2.8469e-39"

-- D-0031. Dividing by the stored tenth rounds to an integer. The
-- rounded product is the original dividend. With exact products
-- the residual for a positive dividend i is -i/2^26 or -i/2^54.
private def tenths (f : FloatFormat) (denominator : Nat) : Bool :=
  let zero := ScalarFloat.ofIntLiteral f 0
  [false, true].all fun negativeX =>
    [false, true].all fun negativeY =>
      let y := ScalarFloat.ofDecimal f negativeY 1 (-1)
      let opposite := negativeX != negativeY
      [1, 2, 3, 4, 5, 6, 7].all fun (i : Int) =>
        let x := (ScalarFloat.ofIntLiteral f i).unary negativeX
        let q := (ScalarFloat.ofIntLiteral f (10 * i)).unary opposite
        let error := mkRat (if negativeX then i else -i) denominator
        let residual := ScalarFloat.round f (.finite error)
        let fused := if opposite then FloatOp.add.evalStored? residual y else some residual
        FloatOp.div.evalStored? x y == some q &&
        FloatOp.mul.evalStored? q y == some x &&
        FloatOp.sub.evalStored? x x == some zero &&
        FloatOp.mod.evalStored? x y == some zero &&
        x.fusedMod? y == fused

#guard tenths .float32 (2^26)
#guard tenths .float64 (2^54)

-- Nonzero remainders with an exact divisor. Two negatives give the
-- opposite of the positive result except at zero, which stays positive.
#guard [FloatFormat.float32, .float64].all fun f =>
  [false, true].all fun negative =>
    let y := ScalarFloat.ofDecimal f negative 375 (-3)
    let cases : List (Int × Nat) := [(1, 250), (2, 125), (3, 0)]
    cases.all fun (i, coefficient) =>
      let x := (ScalarFloat.ofIntLiteral f i).unary negative
      let expected := ScalarFloat.ofDecimal f (negative && coefficient != 0) coefficient (-3)
      FloatOp.mod.evalStored? x y == some expected

-- Opposite signs require the final addition only for a nonzero residue.
#guard [FloatFormat.float32, .float64].all fun f =>
  let x := ScalarFloat.ofDecimal f false 1875 (-4)
  let y := ScalarFloat.ofDecimal f true 25 (-2)
  FloatOp.mod.evalStored? x y == some (ScalarFloat.ofDecimal f true 625 (-4)) &&
  FloatOp.mod.evalStored? (x.unary true) (y.unary true) ==
    some (ScalarFloat.ofDecimal f false 625 (-4))

-- With a rounded divisor the sign adjustment can differ in the last
-- printed digit by format. These are the fourth signed loop results.
private def adjusted (f : FloatFormat) (magnitude : String) : Bool :=
  let x := ScalarFloat.ofDecimal f false 75 (-2)
  let y := ScalarFloat.ofDecimal f true 7 (-1)
  (FloatOp.mod.evalStored? x y).map ScalarFloat.render == some ("-" ++ magnitude) &&
  (FloatOp.mod.evalStored? (x.unary true) (y.unary true)).map ScalarFloat.render == some magnitude

#guard adjusted .float32 "0.65"
#guard adjusted .float64 "0.6499999999999999"

end MojoGrimoireTest.Core.FloatConversionRulings
