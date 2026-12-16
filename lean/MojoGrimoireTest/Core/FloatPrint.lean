import MojoGrimoire.Core.FloatPrint

/-!
Scalar print results on the pin (#1028), including the differing widths
used for printing narrow formats. The raw encodings exercise boundaries
that a decimal source literal can miss.
-/

namespace MojoGrimoireTest.Core.FloatPrint

open MojoGrimoire.Core

private def printed (f : FloatFormat) (bits : Nat) : String :=
  (ScalarFloat.ofBits f bits).render

#guard printed .float64 0 == "0.0"
#guard printed .float32 0x80000000 == "-0.0"
#guard printed .float16 0xfc00 == "-inf"
#guard printed .bfloat16 0x7f80 == "inf"
#guard printed .float64 0xfff0000000000001 == "nan"
#guard printed .float32 0xffc00000 == "nan"
#guard printed .e4m3fn 0xff == "nan"
#guard printed .e4m3fnuz 0x80 == "nan"
#guard printed .e5m2 0x80 == "-0.0"
#guard printed .e5m2fnuz 0xff == "-57344.0"

-- The least subnormals, and neighbours of the first and last normals.
#guard printed .float64 1 == "5e-324"
#guard printed .float64 2 == "1e-323"
#guard printed .float64 0xfffffffffffff == "2.225073858507201e-308"
#guard printed .float64 0x10000000000000 == "2.2250738585072014e-308"
#guard printed .float64 0x10000000000001 == "2.225073858507202e-308"
#guard printed .float64 0x7fefffffffffffff == "1.7976931348623157e+308"
-- A shortest decimal can be smaller than the value it rounds to.
#guard printed .float32 1 == "1e-45"
#guard (ScalarFloat.round .float32 (.finite (1 / 10^45))).bits.toNat == 1
#guard (ScalarFloat.ofDecimal .float32 false 1 (-45)).render == "1e-45"
#guard (ScalarFloat.ofDecimal .float32 true 1 (-45)).render == "-1e-45"
#guard (ScalarFloat.ofDecimal .float64 true 4 (-324)).render == "-5e-324"
#guard (ScalarFloat.ofDecimal .e4m3fn true 1 (-3)).render == "-0.001953125"
#guard (ScalarFloat.ofDecimal .e4m3fnuz true 7 (-4)).render == "-0.0009765625"
#guard (ScalarFloat.ofDecimal .e4m3fn false 9765625 (-10)).render == "0.0"
#guard (ScalarFloat.ofDecimal .e4m3fn false 9765626 (-10)).render == "0.001953125"
#guard printed .float32 2 == "3e-45"
#guard printed .float32 0x7fffff == "1.1754942e-38"
#guard printed .float32 0x800000 == "1.1754944e-38"
#guard printed .float32 0x800001 == "1.1754945e-38"
#guard printed .float32 0x7f7fffff == "3.4028235e+38"
#guard printed .float16 1 == "5.9604645e-08"
#guard printed .float16 0x7bff == "65504.0"
#guard printed .bfloat16 1 == "9.1835e-41"
#guard printed .bfloat16 0x7f7f == "3.3895314e+38"

-- Unlike Float16 and BFloat16, byte formats print with Float64 precision.
#guard printed .e4m3fn 1 == "0.001953125"
#guard printed .e4m3fnuz 1 == "0.0009765625"
#guard printed .e5m2 1 == "1.52587890625e-05"
#guard printed .e5m2fnuz 1 == "7.62939453125e-06"
#guard printed .e5m2 7 == "0.0001068115234375"
#guard ((ScalarFloat.ofBits .e5m2 1).cast .float16).render == "1.5258789e-05"
#guard (ScalarFloat.ofDecimal .float16 false 1 (-1)).render == "0.099975586"
#guard (ScalarFloat.ofDecimal .bfloat16 false 1 (-1)).render == "0.100097656"

-- Integer bounds behind the first decimal exponent estimate.
#guard 10^59 < 2^196 && 2^93 < 10^28

-- Select the notation after finding the shortest decimal, including a
-- carry up to a power of ten and the trailing zero on an integer.
#guard [FloatFormat.float32, .float64].all fun f =>
  (ScalarFloat.ofDecimal f false 1 (-5)).render == "1e-05" &&
  (ScalarFloat.ofDecimal f false 1 (-4)).render == "0.0001" &&
  (ScalarFloat.ofDecimal f true 1 (-1)).render == "-0.1" &&
  (ScalarFloat.ofDecimal f true 12345 (-2)).render == "-123.45" &&
  (ScalarFloat.ofDecimal f false 1 15).render == "1000000000000000.0" &&
  (ScalarFloat.ofDecimal f false 1 16).render == "1e+16" &&
  (ScalarFloat.ofDecimal f true 123 20).render == "-1.23e+22"

#guard printed .float64 0x3fefffffffffffff == "0.9999999999999999"
#guard printed .float64 0x3ff0000000000001 == "1.0000000000000002"
#guard printed .float64 0x3fd3333333333334 == "0.30000000000000004"
#guard printed .float32 0x3f7fffff == "0.99999994"
#guard printed .float32 0x3f800001 == "1.0000001"
#guard printed .float32 3580033109 == "-15597263000000.0"
#guard printed .float64 6613334955297623557 == "1.3222535467730127e+134"

-- At equal distances the even decimal digit wins when both candidates
-- lie in the interval. At 2^-24 the nearer lower boundary excludes it.
#guard printed .float64 0x4300000000000002 == "562949953421312.2"
#guard printed .float64 0x430ffffffffffffe == "1125899906842623.8"
#guard printed .float64 0x3e70000000000000 == "5.960464477539063e-08"
#guard printed .float32 0x4a691b43 == "3819216.8"

end MojoGrimoireTest.Core.FloatPrint
