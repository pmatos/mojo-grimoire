import MojoGrimoire.Core.FloatPowerExp

/-!
Test the last bits of the exponential used for powers. Near the negative
cutoff a power of two made from exponent bits alone becomes zero first.
-/

namespace MojoGrimoireTest.Core.FloatPowerExp

open MojoGrimoire.Core

private def expBits (f : FloatFormat) (x : Rat) : Nat :=
  (FloatPower.expWide (ScalarFloat.round f (.finite x))).bits.toNat

#guard expBits .float64 1 == 0x4005bf0a8b145769
#guard expBits .float64 (-1/2) == 0x3fe368b2fc6f960a
#guard expBits .float64 512 == 0x6e19476504ba852e
#guard expBits .float32 1 == 0x402df854
#guard expBits .float32 (-1/2) == 0x3f1b4598
#guard expBits .float32 32 == 0x568fa1fe
#guard expBits .float16 1 == expBits .float32 1
#guard expBits .bfloat16 1 == expBits .float32 1

-- The scale can be zero, the smallest normal power of two or infinity.
-- Multiplying the smallest normal by a fraction can give a subnormal.
#guard expBits .float64 (-708.84375) == 0
#guard expBits .float64 (-708.71875) == 0xb976149e57214
#guard expBits .float64 709.0625 == 0x7fdf254057105eb6
#guard expBits .float64 709.8125 == 0x7ff0000000000000
#guard expBits .float32 (-87.73828125) == 0
#guard expBits .float32 (-87.66015625) == 0x5c9cae
#guard expBits .float32 88.3515625 == 0x7f309a34
#guard expBits .float32 88.3828125 == 0x7f800000

-- Adjacent encodings on each side of the scale transitions.
private def expFromBits (f : FloatFormat) (raw : Nat) : Nat :=
  (FloatPower.expWide (ScalarFloat.ofBits f raw)).bits.toNat

#guard expFromBits .float64 0xc08625f1a5da9c19 == 0xb504f333f9e96
#guard expFromBits .float64 0xc08625f1a5da9c1a == 0
#guard expFromBits .float64 0x40862b7d369a5aa7 == 0x7fe6a09e667f3910
#guard expFromBits .float64 0x40862b7d369a5aa8 == 0x7ff0000000000000
#guard expFromBits .float32 0xc2af5dc2 == 0x5a826d
#guard expFromBits .float32 0xc2af5dc3 == 0
#guard expFromBits .float32 0x42b0c0a5 == 0x7f3504a1
#guard expFromBits .float32 0x42b0c0a6 == 0x7f800000

#guard [FloatFormat.float64, .float32, .float16, .bfloat16].all fun f =>
  let exp := fun x => (FloatPower.expWide (ScalarFloat.round f x)).value
  exp (.finite 0) == .finite 1 && exp .negativeZero == .finite 1 &&
  exp (.infinity true) == .finite 0 && exp (.infinity false) == .infinity false &&
  exp .nan == .infinity false

end MojoGrimoireTest.Core.FloatPowerExp
