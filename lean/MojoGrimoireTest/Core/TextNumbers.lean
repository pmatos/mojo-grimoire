import MojoGrimoire.Core.TextNumbers

/-!
Numbers read from text in every base, and `Float64` values (#1820). The
expected values are the pinned compiler's
(`tests/sweep/characters/README.md`). `Core/Integer` holds the tests of the
base 10.
-/

namespace MojoGrimoireTest.Core.TextNumbers

open MojoGrimoire.Core

private def reads (text : String) (base value : Int) : Bool :=
  (integerOfText text base).toOption == some value

private def fails (text : String) (base : Int) : Bool :=
  (integerOfText text base).toOption == none

#guard reads "ff" 16 255 && reads "0xFF" 16 255 && reads "0x_ff" 16 255 && reads "-0x10" 16 (-16)
#guard reads "0b11" 2 3 && reads "0O17" 8 15 && reads "zz" 36 1295
-- A prefix of another base is digits, or no number.
#guard reads "0b1" 16 177 && fails "0b1" 8 && fails "0x" 16

-- The base 0 takes the base from the prefix.
#guard reads "0x1f" 0 31 && reads "0b101" 0 5 && reads "0o17" 0 15 && reads "12" 0 12
#guard reads "0" 0 0 && reads "0_0" 0 0 && fails "012" 0 && reads " 0 " 0 0

#guard fails "1" 1 && fails "1" 37 && fails "1" (-2)

private def readsFloat (text : String) (value : ScalarFloat) : Bool :=
  match floatOfText text with
  | .ok x => x == value
  | .error _ => false

private def failsFloat (text : String) : Bool := (floatOfText text).toOption.isNone

private def f (n : Int) : ScalarFloat := .ofInt .float64 n

#guard readsFloat "12" (f 12) && readsFloat " +12.0e-0\n" (f 12) && readsFloat "1200E-2" (f 12)
#guard readsFloat ".5e1" (f 5) && readsFloat "5." (f 5) && readsFloat "-5f" (f (-5))
#guard readsFloat "5Ff" (f 5) && failsFloat "5ff" && failsFloat "inff"
-- Halfway between two values, the even one.
#guard readsFloat "9007199254740993" (f 9007199254740992)
#guard ["", ".", "e5", "1e", "1.2.3", "0x10", "1_000", "- 1", "1 2", "infin"].all failsFloat

end MojoGrimoireTest.Core.TextNumbers
