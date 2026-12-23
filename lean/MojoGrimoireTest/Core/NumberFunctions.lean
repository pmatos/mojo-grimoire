import MojoGrimoire.Core.NumberFunctions

/-!
Tests of the functions of numbers that no operator gives (#1824). Each
expected value is the compiler's (the pinned nightly), as
`tests/sweep/functions/` records it.
-/

namespace MojoGrimoireTest.Core.NumberFunctions

open MojoGrimoire.Core

-- The nearest whole number, the even one from the middle.
#guard [(5/2 : Rat), 7/2, -5/2, 26/10, -26/10].map (FloatNumber.finite · |>.nearest) ==
  [2, 4, -2, 3, -3].map FloatNumber.finite
-- A result of zero keeps the sign.
#guard (FloatNumber.finite (-1/2)).nearest == .zero true
#guard (FloatNumber.finite (1/4)).nearest == .zero false
#guard FloatNumber.nan.nearest == .nan
#guard (FloatNumber.infinity true).nearest == .infinity true

-- The digits of the magnitude.
#guard [2, 8, 16].map (magnitudeDigits · (.ofInt .int (-255))) == ["11111111", "377", "ff"]
#guard magnitudeDigits 16 (.ofInt .int 0) == "0"

/-- `b ** e % m` of three values of `Int`. -/
private def power (b e m : Int) : Option Int :=
  (ScalarInt.powMod? (.ofInt .int b) (.ofInt .int e) (.ofInt .int m)).map (·.toInt)

-- A power of a modulus, with the sign of the modulus.
#guard [power 3 4 5, power 2 100 7, power 7 3 (-5), power 5 0 1, power 5 0 (-3)] ==
  [some 1, some 2, some (-2), some 0, some (-2)]
-- A negative exponent takes the inverse.
#guard [power 2 (-1) 5, power 2 (-2) 5, power 3 (-3) 7, power 5 (-1) 1, power (-3) (-1) 7, power 3 (-3) (-7)] ==
  [some 3, some 4, some 6, some 0, some 2, some (-1)]
-- There is none for the modulus 0 and for a base without an inverse.
#guard [power 2 3 0, power 6 (-1) 9, power 0 (-1) 5] == [none, none, none]

end MojoGrimoireTest.Core.NumberFunctions
