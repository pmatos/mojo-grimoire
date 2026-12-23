import MojoGrimoire.Core.IntegerOps
import MojoGrimoire.Core.Types

/-!
The functions of `std.bit` on one integer (#1906).

Each reads the bits of a number as an unsigned number and gives a number of
the same type, so that a count has the type of what it counts in. A result
that this type does not hold wraps.
-/

namespace MojoGrimoire.Core

/-- The bits of `x` read as a number without a sign. -/
def ScalarInt.pattern (x : ScalarInt) : Nat := x.bits.toNat

/-- How many bits the number `n` has up to its highest 1: none for 0. -/
def bitLength (n : Nat) : Nat := if n == 0 then 0 else n.log2 + 1

/-- How many bits of `x` are 0 above its highest 1: all for 0. -/
def ScalarInt.leadingZeros (x : ScalarInt) : Nat := x.kind.width - bitLength x.pattern

/-- How many bits of `x` are 0 below its lowest 1: all for 0. -/
def ScalarInt.trailingZeros (x : ScalarInt) : Nat :=
  ((List.range x.kind.width).find? x.pattern.testBit).getD x.kind.width

/-- How many bits of `x` are 1. -/
def ScalarInt.ones (x : ScalarInt) : Nat := (List.range x.kind.width).countP x.pattern.testBit

/-- The number `n` with its `parts` lowest digits in the base `b` in the other
order. -/
def reversedDigits (b parts n : Nat) : Nat :=
  ((List.range parts).foldl (fun (acc, n) _ => (acc * b + n % b, n / b)) (0, n)).1

/-- The bits that `x` needs without one for its sign: those of `~x` when it is
negative. -/
def ScalarInt.bitWidth (x : ScalarInt) : Nat := bitLength (if x.toInt < 0 then x.invert else x).pattern

/-- The least `n` for which `2 ** n` is not below `x`. -/
def ScalarInt.log2Ceil (x : ScalarInt) : Nat := if x.toInt ≤ 1 then 0 else bitLength (x.toInt.toNat - 1)

/-- The place of the highest 1 of `x`, and -1 for a number that is not above
0. -/
def ScalarInt.log2Floor (x : ScalarInt) : Int := if x.toInt ≤ 0 then -1 else x.toInt.toNat.log2

/-- The bits of `x` turned by `k` places to the left, or by `-k` to the right
when `k` is negative. A bit that leaves at one end comes in at the other. -/
def ScalarInt.rotate (x : ScalarInt) (k : Int) : ScalarInt :=
  ⟨x.kind, x.bits.rotateLeft (k.emod x.kind.width).toNat⟩

/-- The functions of `std.bit`, by name, but for those that turn
the bits and the next power of two, which `log2_ceil` gives. -/
def bitFunctionTable : List (Name × (ScalarInt → Int)) :=
  [("count_leading_zeros", fun x => x.leadingZeros), ("count_trailing_zeros", fun x => x.trailingZeros),
   ("pop_count", fun x => x.ones), ("bit_reverse", fun x => reversedDigits 2 x.kind.width x.pattern),
   ("byte_swap", fun x => reversedDigits 256 (x.kind.width / 8) x.pattern),
   ("bit_not", fun x => x.invert.toInt), ("bit_width", fun x => x.bitWidth),
   ("log2_floor", (·.log2Floor)), ("log2_ceil", fun x => x.log2Ceil),
   ("prev_power_of_two", fun x => if x.toInt ≤ 0 then 0 else 2 ^ x.toInt.toNat.log2)]

end MojoGrimoire.Core
