import MojoGrimoire.Core.Integer

/-!
Scalar names, signed and unsigned boundaries and conversions on the
pinned x86-64 target (#1331).
-/

namespace MojoGrimoireTest.Core.Integer

open MojoGrimoire.Core

private def kinds : List (IntKind × String × Nat × Bool) :=
  [(.int, "Int", 64, true), (.uint, "UInt", 64, false),
   (.int8, "Int8", 8, true), (.uint8, "UInt8", 8, false),
   (.int16, "Int16", 16, true), (.uint16, "UInt16", 16, false),
   (.int32, "Int32", 32, true), (.uint32, "UInt32", 32, false),
   (.int64, "Int64", 64, true), (.uint64, "UInt64", 64, false)]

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
  (scalar k (2 ^ 128 + 9)).toInt == 9

#guard (scalar .uint64 18446744073709551615).toInt == 18446744073709551615
#guard (scalar .uint64 18446744073709551615).cast .int == scalar .int (-1)
#guard (scalar .int8 (-1)).cast .uint64 == scalar .uint64 18446744073709551615
#guard (scalar .uint8 (-1)).cast .int16 == scalar .int16 255
#guard (scalar .int8 128).cast .int16 == scalar .int16 (-128)
#guard (scalar .int16 255).cast .int8 == scalar .int8 (-1)
#guard (scalar .uint16 65538).cast .int == scalar .int 2
#guard (scalar .int8 (-129)).toInt == 127

end MojoGrimoireTest.Core.Integer
