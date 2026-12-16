import MojoGrimoire.Core.FloatPrint
import MojoGrimoire.Core.FloatSpecial

/-!
Numerical controls for the two special formats in #1028. The exponent-only
decimal conversion follows the cast through Float32 (D-0029). Its integer
literal and stored integer conversions are separate.
-/

namespace MojoGrimoireTest.Core.FloatSpecial

open MojoGrimoire.Core

private def four := SpecialFloatFormat.e2m1fn
private def scale := SpecialFloatFormat.e8m0fnu

#guard SpecialFloatFormat.all == [four, scale]
#guard SpecialFloatFormat.ofName? "Float4_e2m1fn" == some four
#guard SpecialFloatFormat.ofName? "Float8_e8m0fnu" == some scale
#guard SpecialFloatFormat.ofDType? "float4_e2m1fn" == some four
#guard SpecialFloatFormat.ofDType? "float8_e8m0fnu" 1 == some scale
#guard SpecialFloatFormat.ofDType? "float8_e8m0fnu" 2 == none
#guard SpecialFloatFormat.ofName? "float4_e2m1fn" == none

private def widen (x : SpecialFloat) := (x.cast .float32).render

#guard widen (SpecialFloat.ofDecimal four false 7 0) == "4.0"
#guard widen (SpecialFloat.ofIntLiteral four 7) == "6.0"
#guard (SpecialFloat.ofDecimal scale false 1 0).render? == some "2**0"
#guard (SpecialFloat.ofIntLiteral scale 5).render? == some "2**2"
#guard (SpecialFloat.ofInt scale (ScalarInt.ofInt .int 5)).render? == some "2**3"

/- The ordering of the comparison results matches the paired controls. -/
private def comparisons (x y : SpecialFloat) : Option (List Bool) :=
  [FloatCmp.eq, .ne, .lt, .le, .gt, .ge].mapM fun op => op.evalSpecial? x y

private def ordered (x y : SpecialFloat) (a b : Int) : Bool :=
  comparisons x y == some [a == b, a != b, decide (a < b), decide (a ≤ b),
    decide (a > b), decide (a ≥ b)]

private def nibble (i : Nat) := SpecialFloat.ofBits four i
private def power (i : Nat) := SpecialFloat.ofBits scale i

#guard SpecialFloat.ofBits four == nibble 16
#guard SpecialFloat.ofBits scale == power 256
#guard ((List.range 16).map (fun i => widen (nibble i))) ==
  ["0.0", "0.5", "1.0", "1.5", "2.0", "3.0", "4.0", "6.0",
   "-0.0", "-0.5", "-1.0", "-1.5", "-2.0", "-3.0", "-4.0", "-6.0"]
#guard (List.range 16).all fun i =>
  let x := nibble i
  x.render? == none && x.abs == nibble (i % 8) &&
    SpecialFloat.ofFloat four (x.cast .float32) == x

-- Magnitude codes from the products widened to Float32, indexed by the two
-- positive encodings. Each cell has four sign combinations, including zero.
private def products : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 2, 2, 3, 4, 5],
  #[0, 1, 2, 3, 4, 5, 6, 7],
  #[0, 2, 3, 4, 5, 6, 7, 7],
  #[0, 2, 4, 5, 6, 7, 7, 7],
  #[0, 3, 5, 6, 7, 7, 7, 7],
  #[0, 4, 6, 7, 7, 7, 7, 7],
  #[0, 5, 7, 7, 7, 7, 7, 7]
]

-- Integer ranks agree exactly at the two zero encodings.
private def rank (i : Nat) : Int := if i < 8 then i else -((i % 8 : Nat) : Int)

#guard (List.range 16).all fun i =>
  (List.range 16).all fun j =>
    let x := nibble i
    let y := nibble j
    let sign := if i / 8 == j / 8 then 0 else 8
    let m := products[i % 8]? >>= (·[j % 8]?)
    m.isSome && x.mul? y == m.map (fun k => nibble (sign + k)) &&
      ordered x y (rank i) (rank j)

-- All 255 finite powers, including the Float32 subnormal at encoding zero.
#guard (List.range 255).all fun b =>
  let x := power b
  let wide := x.cast .float32
  wide.bits.toNat == (if b == 0 then 0x00400000 else b * 2^23) &&
    SpecialFloat.ofFloat scale wide == x && x.abs == x &&
    x.render? == some ("2**" ++ toString ((b : Int) - 127))

-- Every sum of finite exponents from -254 through 254 occurs once.
-- Equal powers alternate with adjacent powers in both orders.
#guard (List.range 509).all fun n =>
  let i := n / 2
  let j := n - i
  let (a, b) := if i % 2 == 0 then (i, j) else (j, i)
  let x := power a
  let y := power b
  x.mul? y == some (power (min 255 (n - 127))) && ordered x y a b

#guard [nibble 4, power 128].all fun x =>
  [FloatFormat.float16, .bfloat16, .float32, .float64].all fun f =>
    (x.cast f).render == "2.0"
#guard (power 255).render? == some "nan"
#guard ((power 255).cast .float32).bits.toNat == 0x7fffffff
#guard (power 255).mul? (power 0) == some (power 255)
#guard [power 0, power 254, power 255].all fun x =>
  let unordered := some [false, true, false, false, false, false]
  comparisons (power 255) x == unordered && comparisons x (power 255) == unordered
#guard (power 127).mul? (nibble 2) == none
#guard comparisons (nibble 2) (power 127) == none

-- Four-bit midpoint ties choose the even low bit, including both zeros.
#guard [false, true].all fun negative =>
  [25, 75, 125, 175, 250, 350, 500, 699, 700].map (fun n =>
    SpecialFloat.ofDecimal four negative n (-2)) ==
    [0, 2, 2, 4, 4, 6, 6, 7, 6].map (fun b => nibble (b + if negative then 8 else 0))

-- Rounding to Float64 first would lose the excess above 0.25 and 1.25.
#guard
  let cases : List (Nat × Int × Nat × Nat) :=
    [(25000000000000001, -17, 1, 0), (12500000000000001, -16, 3, 2)]
  cases.all fun (n, e, direct, stored) =>
    SpecialFloat.ofDecimal four false n e == nibble direct &&
      SpecialFloat.ofFloat four (ScalarFloat.ofDecimal .float64 false n e) == nibble stored

-- A decimal overflow gives four. Finite stored values and integers
-- saturate at six. Infinity and NaN become zeros with their original sign.
#guard SpecialFloat.ofDecimal four true 1 309 == nibble 14
#guard SpecialFloat.ofDecimal four true 0 999999 == nibble 8
#guard SpecialFloat.ofDecimal four true 1 (-999999) == nibble 8
#guard SpecialFloat.ofDecimal four false 1 999999 == nibble 6
#guard SpecialFloat.ofFloat four (ScalarFloat.ofDecimal .float64 false 1 40) == nibble 7
#guard SpecialFloat.ofInt four (ScalarInt.ofInt .int (-8)) == nibble 15
#guard SpecialFloat.ofInt four (ScalarInt.ofInt .int8 255) == nibble 10
#guard SpecialFloat.ofInt four (ScalarInt.ofInt .uint8 255) == nibble 7
#guard SpecialFloat.ofIntLiteral four (-5) == nibble 14
#guard SpecialFloat.ofIntLiteral four (2^200) == nibble 7
#guard [0x7f800000, 0x7fc00000].all fun b =>
  SpecialFloat.ofFloat four (ScalarFloat.ofBits .float32 b) == nibble 0 &&
    SpecialFloat.ofFloat four (ScalarFloat.ofBits .float32 (b + 0x80000000)) == nibble 8

-- The exponent-only conversion rounds the Float32 magnitude up. Exercise
-- adjacent bits around the first two powers, the finite ceiling and infinity.
#guard [0, 1, 0x003fffff, 0x00400000, 0x00400001, 0x007fffff, 0x00800000, 0x00800001,
        0x7f000000, 0x7f000001, 0x7f7fffff, 0x7f800000, 0xff800000].map (fun b =>
          SpecialFloat.ofFloat scale (ScalarFloat.ofBits .float32 b)) ==
  [0, 0, 0, 0, 1, 1, 1, 2, 254, 254, 254, 255, 255].map power

-- Exponent-only integer literals round to nearest with upward ties.
-- Stored integers can first lose a low bit in Float32.
#guard [0, -1, 3, 5, -6, 11, 12, 23, -24, 16777218].map (SpecialFloat.ofIntLiteral scale) ==
  [0, 127, 129, 129, 130, 130, 131, 131, 132, 151].map power
#guard [0, -1, 3, 5, -6, 11, 12, 23, -24, 16777217, 16777218].map
    (fun n => SpecialFloat.ofInt scale (ScalarInt.ofInt .int n)) ==
  [0, 127, 129, 130, 130, 131, 131, 132, 132, 151, 152].map power
#guard SpecialFloat.ofIntLiteral scale (3 * 2^60 - 1) == power 188
#guard SpecialFloat.ofIntLiteral scale (3 * 2^60) == power 189
#guard SpecialFloat.ofIntLiteral scale (3 * 2^126 - 1) == power 254
#guard SpecialFloat.ofIntLiteral scale (3 * 2^126) == power 255
#guard SpecialFloat.ofIntLiteral scale (-(2^200)) == power 255

-- D-0029. All 24 explicit conversions through Float32 and Float64
-- agree on these printed exponents. The ruled literal path uses Float32.
private def scaleExamples : List (Nat × Int × Int) := [
  (125, -3, -3), (25, -2, -2), (5, -1, -1), (10, -1, 0),
  (20, -1, 1), (40, -1, 2), (80, -1, 3), (160, -1, 4),
  (1, -1, -3), (375, -3, -1), (75, -2, 0), (15, -1, 1),
  (275, -2, 2), (4125, -3, 3), (8875, -3, 4), (10000, -1, 10),
  (10000001, -7, 1), (20000002, -7, 2), (99999997, -8, 0), (39999999, -7, 2),
  (125, -1, 4), (121, -1, 4), (125, -2, 1), (1280, -1, 7)
]

#guard scaleExamples.all fun (n, e, expected) =>
  let x := SpecialFloat.ofDecimal scale false n e
  x.render? == some ("2**" ++ toString expected) &&
    [FloatFormat.float32, .float64].all fun f =>
      x == SpecialFloat.ofFloat scale (ScalarFloat.ofDecimal f false n e)

-- This decimal lies just above a Float32 midpoint. Its stored Float64
-- value is exactly at the midpoint and narrows to the even endpoint.
#guard [false, true].all fun negative =>
  let (n, e) : Nat × Int := (10000000596046448, -16)
  let x := SpecialFloat.ofDecimal scale negative n e
  let via (f : FloatFormat) :=
    SpecialFloat.ofFloat scale (ScalarFloat.ofDecimal f negative n e)
  x == power 128 && x == via .float32 && via .float64 == power 127
#guard SpecialFloat.ofDecimal scale true 0 0 == power 0

end MojoGrimoireTest.Core.FloatSpecial
