import MojoGrimoire.Parse.Decimal
import MojoGrimoire.Parse.Lexer
import MojoGrimoire.Core.FloatPrint

/-!
Decimal floating-point spellings (#1028). The integer part, if present,
comes from the same scanner that handles ordinary integers. Check what
was read and what remains, then round the exact result to a chosen type.
The language examples were checked on Mojo 1.4.0.dev2026121305, default and -O0.
-/

namespace MojoGrimoireTest.Parse.DecimalLiterals

open MojoGrimoire.Parse MojoGrimoire.Core

private def decimal (cs : List Char) : Except String (Option (Decimal × List Char)) := do
  if let c :: tail := cs then
    if c.isDigit then
      let (value, rest) ← (scanInteger 2 c tail).mapError (·.message)
      return ← scanDecimal (some value) rest
  scanDecimal none cs

private def reads (text : String) (coefficient : Nat) (exponent : Int)
    (tail : String := "") : Bool :=
  match decimal text.toList with
  | .ok (some (value, rest)) => value == ⟨coefficient, exponent⟩ && rest == tail.toList
  | _ => false

-- Every fractional digit counts, including zeros on either side of
-- another digit and every digit of a zero fraction.
#guard reads "1.5" 15 (-1)
#guard reads "1.005" 1005 (-3)
#guard reads "1.0050" 10050 (-4)
#guard reads ".1" 1 (-1)
#guard reads ".01" 1 (-2)
#guard reads "1.0" 10 (-1)
#guard reads "1.000" 1000 (-3)
#guard reads ".000" 0 (-3)
#guard reads "0." 0 0
#guard reads "00.5" 5 (-1)
#guard reads "000__." 0 0
#guard reads "1_2_3_.4" 1234 (-1)
#guard reads "0_0___.01_0__" 10 (-3)
#guard reads "0_0___.1_0__" 10 (-2)
#guard reads "340282366920938463463374607431768211456.01" 34028236692093846346337460743176821145601 (-2)

-- A dot next to an integer belongs to the number. A second dot can be
-- the start of a member. An underscore cannot begin a fractional part.
#guard reads "1.copy()" 1 0 "copy()"
#guard reads "2..copy()" 2 0 ".copy()"
#guard reads "1.0.copy()" 10 (-1) ".copy()"
#guard reads "1._0" 1 0 "_0"
#guard reads "1.0and True" 10 (-1) "and True"
#guard reads "1....01" 1 0 "...01"
#guard reads ".0x" 0 (-1) "x"
#guard reads ".5 + .125" 5 (-1) " + .125"
#guard reads "1.+2" 1 0 "+2"
#guard reads "1.\n    01" 1 0 "\n    01"

private def noDecimal (text : String) : Bool :=
  match decimal text.toList with
  | .ok none => true
  | _ => false

#guard ["", "1", "0__", "1 .copy()", "(1).copy()", "1 .5", "_1.5", ".copy()", "._1",
    ".", ".e1", "...01", "-.5", "+.5", "e-01", "001.2", "0_1e3", "0xff.02", "0b1.2",
    "0o5e+4", "0x1e+2", "0xff.copy()"].all noDecimal

-- The exponent is signed. Its digits may start with zeros. Signs and
-- names after an exponent start fresh tokens.
#guard reads "12e-02" 12 (-2)
#guard reads "1.e-2" 1 (-2)
#guard reads "1.0E-2" 10 (-3)
#guard reads ".01e+02" 1 0
#guard reads ".1e+02" 1 1
#guard reads "1.00__1e2_" 1001 (-1)
#guard reads "1.1e2_" 11 1
#guard reads "1_2.0_05_0e-0_1" 120050 (-5)
#guard reads "1_2__e+03" 12 3
#guard reads "1.0__e+2" 10 1
#guard reads "0e+001___2" 0 12
#guard reads ".0e0_1_" 0 0
#guard reads "1.0e+1__2" 10 11
#guard reads "1e2.copy()" 1 2 ".copy()"
#guard reads "1e2.0" 1 2 ".0"
#guard reads "1e2e-01" 1 2 "e-01"
#guard reads "1E+0x" 1 0 "x"
#guard reads "1e-0b2" 1 0 "b2"
#guard reads "1E-1or False" 1 (-1) "or False"
#guard reads "1.0 e+2" 10 (-1) " e+2"
#guard reads "1.e+2 - 3" 1 2 " - 3"

-- Structural checks only. The exponent is exact even beyond a machine word.
#guard reads "1.0e+18446744073709551616" 10 18446744073709551615
#guard reads ".5e-18446744073709551616" 5 (-18446744073709551617)

private def missingDigit (text : String) : Bool :=
  match decimal text.toList with
  | .error msg => msg == "expected a digit after the exponent"
  | _ => false

-- Even with an earlier malformed declaration these spellings cause a
-- text error on the exponent's own line.
#guard ["1e_2", "1_2e+", "0e", ".1e-", "1.e- 02", "1.E+_4", "1e-_2", "1efoo",
    "1.egg", "1.00e+-3", "1.e++2", "1.0_e-_2", "1e\n    +01", "1e+\n    01"].all missingDigit

-- The sign is a separate operator. Only a complete spelling is rounded.
private def printed (f : FloatFormat) (text expected : String) : Bool :=
  let (negative, chars) := match text.toList with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  match decimal chars with
  | .ok (some (d, [])) =>
    (ScalarFloat.ofDecimal f negative d.coefficient d.exponent).render == expected
  | _ => false

#guard printed .float64 "1.5" "1.5"
#guard printed .float64 "1.0050" "1.005"
#guard printed .float64 "+.5" "0.5"
#guard printed .float64 "9_007_199_254_740_99_3e0" "9007199254740992.0"
#guard printed .float64 "4e-3_24" "5e-324"
#guard printed .float64 "-0e+999" "-0.0"
#guard printed .float32 "-.1e-44" "-1e-45"
#guard printed .float16 "65_520." "inf"
#guard printed .bfloat16 ".00390625e0" "0.00390625"
#guard printed .e4m3fn ".000_976_562_5" "0.0"
#guard printed .e4m3fn ".000_976_562_6" "0.001953125"
#guard printed .e4m3fnuz "-.0" "0.0"
#guard printed .e5m2 "1_2_3_.4" "128.0"
#guard printed .e5m2fnuz "-7.e-06" "-7.62939453125e-06"

end MojoGrimoireTest.Parse.DecimalLiterals
