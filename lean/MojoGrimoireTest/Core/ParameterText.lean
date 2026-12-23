import MojoGrimoire.Core.ParameterText

/-!
Tests of numbers as the name of a struct writes them (#1814). Each text is
the pinned compiler's (`tests/sweep/generic-structs/printed.cases.json`).
-/

namespace MojoGrimoireTest.Core.ParameterText

open MojoGrimoire.Core

private def float (f : FloatFormat) (q : Rat) : Option String := (ScalarFloat.ofLiteral f (.finite q)).parameterText

-- As many digits as any value of the type needs, without the zeros at the end.
#guard float .float64 (1 / 10) == some "0.10000000000000001"
#guard float .float32 (1 / 10) == some "0.100000001"
#guard float .float16 (1 / 10) == some "0.099976"
#guard float .bfloat16 (1 / 10) == some "0.1001"
#guard float .float64 (3 / 2) == some "1.5"
#guard float .float64 2 == some "2"

-- An exponent where more than three zeros would fill up the places.
#guard float .float64 1000 == some "1000"
#guard float .float64 10000 == some "1.0E+4"
#guard float .float64 12000 == some "12000"
#guard float .float16 60000 == some "6.0E+4"
#guard float .float64 (1 / 1000) == some "0.001"
#guard float .float64 (-25 / 1000000) == some "-2.5000000000000001E-5"

-- A number says its type.
#guard numberParameter (.int .int) (.int (.ofInt .int (-3))) == some "-3 : SIMD[DType.int, 1]"

end MojoGrimoireTest.Core.ParameterText
