import MojoGrimoire.Core.FloatPowerLog

/-!
Direct arithmetic tests for the two logarithm calculations used by powers.
These test the stored outputs, including last-bit differences.
-/

namespace MojoGrimoireTest.Core.FloatPowerLog

open MojoGrimoire.Core

private def bits (f : FloatFormat) (x : FloatNumber) : Nat :=
  (ScalarFloat.round f x).bits.toNat

private def residual (f : FloatFormat) (x : Rat) : Nat :=
  let a := FloatPower.rounded f (.finite x)
  let square := FloatPower.rounded f (a.mul a)
  bits f (FloatPower.fused f a a square.neg)

-- A subtract-after-multiply rounded separately would give zero.
#guard residual .float64 2.50000000001 == 0x3b5e392064000000
#guard residual .float32 2.5001 == 0xb47548dc
#guard FloatPower.fused .float64 (.infinity false) (.finite 0) (.finite 1) == .nan

private def logBits (f : FloatFormat) (q : Rat) : Nat :=
  (FloatPower.logWide (ScalarFloat.round f (.finite q))).bits.toNat

#guard logBits .float64 1 == 0
#guard logBits .float32 1 == 0
#guard logBits .float64 (5/2) == 0x3fed5240f0e0e078
#guard logBits .float32 (5/2) == 0x3f6a9208
#guard logBits .float64 (1/2) == 0xbfe62e42fefa39ef
#guard logBits .float32 (1/2) == 0xbf317218

-- Exactly at the rounded square root of one half, keep the fraction.
-- Immediately below, double it and reduce the exponent.
private def nearCutoff (f : FloatFormat) (raw : Nat) : Int × Nat :=
  let x := ScalarFloat.ofBits f raw
  ((FloatPower.reduceLog x).1, (FloatPower.logWide x).bits.toNat)

#guard nearCutoff .float64 0x3fe6a09e667f3bcc == (-1, 0xbfd62e42fefa39f1)
#guard nearCutoff .float64 0x3fe6a09e667f3bcd == (0, 0xbfd62e42fefa39ee)
#guard nearCutoff .float32 0x3f3504f2 == (-1, 0xbeb1721c)
#guard nearCutoff .float32 0x3f3504f3 == (0, 0xbeb17218)

-- Contracting the low correction changes the last bit for this input.
private def near := ScalarFloat.round .float64 (.finite (20895/8003))
#guard (FloatPower.logWide near false).bits.toNat == 0x3feeb5cefc0f4c1a
#guard (FloatPower.logWide near true).bits.toNat == 0x3feeb5cefc0f4c19

-- The sum of the two polynomial contributions also contracts.
private def nearHalf := ScalarFloat.round .float64 (.finite (5760/8003))
#guard (FloatPower.logWide nearHalf false).bits.toNat == 0xbfd50c5a7dc4724e
#guard (FloatPower.logWide nearHalf true).bits.toNat == 0xbfd50c5a7dc4724f

#guard logBits .float16 (5/2) == logBits .float32 (5/2)
#guard logBits .bfloat16 (5/2) == logBits .float32 (5/2)
#guard (FloatPower.logWide (ScalarFloat.ofBits .float64 1)).bits.toNat == 0xc0874385446d71c3
#guard (FloatPower.logWide (ScalarFloat.ofBits .float32 1)).bits.toNat == 0xc2ce8ed0

#guard [FloatFormat.float64, .float32, .float16, .bfloat16].all fun f =>
  let log := fun x => (FloatPower.logWide (ScalarFloat.round f x)).value
  log (.finite 0) == .infinity true && log .negativeZero == .infinity true &&
  log (.finite (-1)) == .nan && log (.infinity true) == .nan &&
  log (.infinity false) == .infinity false && log .nan == .nan

end MojoGrimoireTest.Core.FloatPowerLog
