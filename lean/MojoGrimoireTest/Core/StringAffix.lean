import MojoGrimoire.Core.StringAffix

/-!
String prefix and suffix tests from the pinned Mojo (#238).
-/

namespace MojoGrimoireTest.Core.StringAffix

open MojoGrimoire.Core

-- Omitted offsets, a start alone and the sign of that start.
#guard stringStartsWith "data/report.csv" "data/"
#guard stringEndsWith "data/report.csv" ".csv"
#guard !stringStartsWith "data/report.csv" "Data/"
#guard !stringEndsWith "data/report.csv" ".CSV"
#guard stringStartsWith "Aé💡!" "é" 1
#guard stringEndsWith "Aé💡!" "!" 3
#guard stringStartsWith "Aé💡!" "!" (-1)
#guard stringEndsWith "Aé💡!" "!" (-1)
#guard !stringEndsWith "Aé💡!" "💡" 1
#guard stringStartsWith "abc" "c" (-1) (-1)
#guard !stringEndsWith "abc" "" 4

private def both (text word : String) (startByte endByte : Int) : Bool × Bool :=
  (stringStartsWith text word startByte endByte, stringEndsWith text word startByte endByte)

-- The byte boundaries are 0, 1, 3, 7 and 8. An end of -1 includes the last byte.
#guard both "Aé💡!" "é" 1 7 == (true, false)
#guard both "Aé💡!" "💡" 1 7 == (false, true)
#guard both "Aé💡!" "💡" (-5) 7 == (true, true)
#guard both "Aé💡!" "é" (-7) (-5) == (true, true)
#guard both "Aé💡!" "é💡" 1 (-1) == (true, false)
#guard both "Aé💡!" "💡!" 1 7 == (false, false)
#guard both "Aé💡!" "é💢" 1 7 == (false, false)

-- Empty matches require ordered bounds, even at the end of the string.
#guard both "" "" 0 (-1) == (true, true)
#guard both "" "" 1 (-1) == (false, false)
#guard both "" "x" 0 (-1) == (false, false)
#guard both "Aé💡!" "" 1 1 == (true, true)
#guard both "Aé💡!" "" 8 8 == (true, true)
#guard both "Aé💡!" "" 9 100 == (false, false)
#guard both "Aé💡!" "" 7 3 == (false, false)
#guard both "Aé💡!" "é" 1 1 == (false, false)

-- Clip negative offsets at zero and the end at the byte length.
#guard both "abc" "a" (-10) (-2) == (true, true)
#guard both "abc" "" (-10) (-8) == (true, true)
#guard both "abc" "abc" 1 100 == (false, false)
#guard both "Aé💡!" "Aé💡!" (-(2 ^ 63)) (2 ^ 63 - 1) == (true, true)
#guard both "Aé💡!" "" (2 ^ 63 - 1) (2 ^ 63 - 1) == (false, false)
#guard both "Aé💡!" "!" (2 ^ 63 - 1) (-1) == (false, false)
#guard both "Aé💡!" "" 0 (-(2 ^ 63)) == (true, true)

-- Comparison includes zero bytes and distinguishes the two spellings of é.
#guard both "a\x00b\x00c" "\x00b" 1 4 == (true, false)
#guard both "a\x00b\x00c" "b\x00" 1 4 == (false, true)
#guard both "a\x00b\x00c" "\x00x" 1 4 == (false, false)
#guard both "e\u0301|é!" "é" 0 3 == (false, false)
#guard both "e\u0301|é!" "e\u0301" 0 3 == (true, true)
#guard both "e\u0301|é!" "é" 4 6 == (true, true)
#guard both "e\u0301|é!" "\u0301" 1 3 == (true, true)

end MojoGrimoireTest.Core.StringAffix
