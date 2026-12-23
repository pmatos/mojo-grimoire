import MojoGrimoire.Core.TextNumbers

/-!
Scalar names, signed and unsigned boundaries and conversions on the
pinned x86-64 target (#1331), and decimal conversion from text (#238).
-/

namespace MojoGrimoireTest.Core.Integer

open MojoGrimoire.Core

private def kinds : List (IntKind × String × Nat × Bool) :=
  [(.int, "Int", 64, true), (.uint, "UInt", 64, false),
   (.int8, "Int8", 8, true), (.uint8, "UInt8", 8, false),
   (.int16, "Int16", 16, true), (.uint16, "UInt16", 16, false),
   (.int32, "Int32", 32, true), (.uint32, "UInt32", 32, false),
   (.int64, "Int64", 64, true), (.uint64, "UInt64", 64, false),
   (.int128, "Int128", 128, true), (.uint128, "UInt128", 128, false),
   (.int256, "Int256", 256, true), (.uint256, "UInt256", 256, false)]

#guard kinds.all fun (k, name, width, signed) =>
  k.name == name && k.width == width && k.signed == signed &&
  IntKind.ofName? name == some k && IntKind.ofDType? name.toLower == some k &&
  IntKind.ofDType? name.toLower 1 == some k && IntKind.ofDType? name.toLower 2 == none

#guard IntKind.ofName? "int8" == none
#guard IntKind.ofName? "Float32" == none
#guard IntKind.ofDType? "Int8" == none
#guard IntKind.ofDType? "index" == none
#guard IntKind.ofDType? "int8" 0 == none

private def scalar := ScalarInt.ofInt

#guard scalar .int 3 != scalar .int64 3
#guard scalar .uint 3 != scalar .uint64 3
#guard scalar .int8 (-1) != scalar .uint8 255

#guard kinds.all fun (k, _, width, signed) =>
  let modulus : Int := 2 ^ width
  let half := modulus / 2
  (scalar k modulus).toInt == 0 &&
  (scalar k (half - 1)).toInt == half - 1 &&
  (scalar k half).toInt == (if signed then -half else half) &&
  (scalar k (-half - 1)).toInt == half - 1 &&
  (scalar k (-1)).toInt == (if signed then -1 else modulus - 1) &&
  (scalar k (2 ^ 256 + 9)).toInt == 9

#guard (scalar .uint64 18446744073709551615).toInt == 18446744073709551615
#guard (scalar .uint64 18446744073709551615).cast .int == scalar .int (-1)
#guard (scalar .int8 (-1)).cast .uint64 == scalar .uint64 18446744073709551615
#guard (scalar .uint8 (-1)).cast .int16 == scalar .int16 255
#guard (scalar .int8 128).cast .int16 == scalar .int16 (-128)
#guard (scalar .int16 255).cast .int8 == scalar .int8 (-1)
#guard (scalar .uint16 65538).cast .int == scalar .int 2
#guard (scalar .int8 (-129)).toInt == 127

-- Conversion from text has its own decimal spelling rules (#238).
#guard (integerOfText "  +0001_2_3\t").toOption == some 123
#guard (integerOfText "-0_0").toOption == some 0
#guard (integerOfText "9_223_372_036_854_775_807").toOption == some (2 ^ 63 - 1)
#guard (integerOfText "-9223372036854775808").toOption == some (-(2 ^ 63))
#guard (integerOfText ("-" ++ String.ofList (List.replicate 4096 '0') ++ "7")).toOption == some (-7)

private def rejects (text : String) (overflow : Bool := false) : Bool :=
  let suffix := if overflow then " String expresses an integer too large to store in Int." else ""
  match integerOfText text with
  | .error msg => msg == s!"String is not convertible to integer with base 10: '{text}'{suffix}"
  | .ok _ => false

-- For each ASCII character around a signed number, the sign prevents a
-- leading digit from turning into part of a different valid number.
#guard (List.range 128).all fun n =>
  let c := String.singleton (Char.ofNat n)
  let text := c ++ "-3" ++ c
  if [9, 10, 11, 12, 13, 28, 29, 30, 32].contains n then (integerOfText text).toOption == some (-3)
  else rejects text

#guard ["", "  ", "+", "-", "- 2", "++1", "+-1", "1 2", "  7\t2 ", "_1", "+_1",
        "0__1", "1_", "1_ ", "0x10", "0o7", "0b1", "1e2", "3.0", "１２", "٣",
        "\u00a09", "1\x00", "7'\n", "922337203685477580a", "922337203685477580_",
        "9223372036854775807 x"].all (rejects ·)

-- A non-space after a magnitude above the multiplication cutoff can
-- signal overflow even if the next character would be invalid.
#guard ["9223372036854775808", "-9223372036854775809", " +922337203685477580_8 ",
        "922337203685477581a", "9223372036854775807_", "-9223372036854775808_",
        String.ofList (List.replicate 4096 '9')].all (rejects · true)

end MojoGrimoireTest.Core.Integer
