import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the functions of `std.bit` (#1906). Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/bits/` records it.
-/

namespace MojoGrimoireTest.Parse.BitFunctions

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a program that imports the names `xs` from `std.bit` and whose `main`
has the body `body` does; `none` when it is not read. -/
private def outcome (xs : String) (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate (s!"from std.bit import {xs}" :: "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

/-- What such a program prints for `e`. -/
private def shown (xs e : String) : Option (List String) :=
  match outcome xs [s!"print({e})"] with
  | some (.finished ls) => some ls
  | _ => none

/-- The error of the checker for such a program. -/
private def rejection (xs e : String) : Option CheckError :=
  match outcome xs [s!"print({e})"] with
  | some (.rejected r) => some r.error
  | _ => none

-- A count reads the bits, those of a negative number too, and is the whole
-- width for 0.
#guard shown "count_leading_zeros" "count_leading_zeros(1), count_leading_zeros(-1), count_leading_zeros(UInt8(0))"
  == some ["63 0 8"]
#guard shown "count_trailing_zeros" "count_trailing_zeros(val=40), count_trailing_zeros(Int16(0)), count_trailing_zeros(-8)"
  == some ["3 16 3"]
#guard shown "pop_count, bit_not, bit_width" "pop_count(Int8(-1)), bit_not(5), bit_width(5), bit_width(-5), bit_width(0)"
  == some ["8 -6 3 3 0"]
#guard shown "bit_reverse, byte_swap" "bit_reverse(UInt8(1)), bit_reverse(Int8(1)), byte_swap(UInt16(1)), byte_swap(UInt8(7))"
  == some ["128 -128 256 7"]

-- Logarithms and powers of two.
#guard shown "log2_floor, log2_ceil" "log2_floor(9), log2_floor(0), log2_floor(UInt8(0)), log2_ceil(9), log2_ceil(8), log2_ceil(-3)"
  == some ["3 -1 255 4 3 0"]
#guard shown "next_power_of_two, prev_power_of_two"
    "next_power_of_two(17), next_power_of_two(-4), prev_power_of_two(17), prev_power_of_two(-4), prev_power_of_two(UInt8(255))"
  == some ["32 1 16 0 128"]
-- A power that the type does not hold is undefined.
#guard outcome "next_power_of_two" ["print(next_power_of_two(UInt8(129)))"] matches some (.outside ..)
#guard outcome "next_power_of_two" ["print(next_power_of_two(Int8(65)))"] matches some (.outside ..)

-- Turns.
#guard shown "rotate_bits_left, rotate_bits_right"
    "rotate_bits_left[1](UInt8(129)), rotate_bits_right[1](UInt8(129)), rotate_bits_left[-9](UInt8(129)), rotate_bits_left[shift=1](x=3)"
  == some ["3 192 192 6"]

-- A call where a constant must stand.
#guard outcome "count_trailing_zeros" ["comptime N = count_trailing_zeros(16)", "print(N)"] == some (.finished ["4"])

-- The result has the argument's type, and calls that do not fit.
#guard outcome "count_leading_zeros" ["var n: Int = count_leading_zeros(UInt64(1))", "print(n)"] matches
  some (.rejected ⟨_, .typeMismatch ..⟩)
#guard rejection "count_leading_zeros" "count_leading_zeros(1.5)" matches some (.violatedConstraint ..)
#guard rejection "count_leading_zeros" "count_leading_zeros(True)" matches some (.typeMismatch ..)
#guard rejection "count_leading_zeros" "count_leading_zeros(1, 2)" matches some (.arityMismatch ..)
#guard rejection "rotate_bits_left" "rotate_bits_left(UInt8(3))" matches some (.arityMismatch ..)
#guard rejection "pop_count" "count_leading_zeros(1)" matches some (.unknownVariable ..)

end MojoGrimoireTest.Parse.BitFunctions
