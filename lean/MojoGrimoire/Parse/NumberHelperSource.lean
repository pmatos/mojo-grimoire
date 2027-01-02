import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.Decimal

/-!
The functions of `std.math` that count, multiply and scale numbers (`iota`, `mulhi`, `ulp` and others),
those of `std.math.uutils`, `std.math.polynomial` and `std.bit.mask`, and `FastDiv` of `std.utils.fast_div`
(#2513), as declarations in the language itself. The rule is in `tests/sweep/number-helpers/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The constant of `std.math.constants` that `std.math` leaves out (#2513). -/
def ownConstants : List (Name × Decimal) := [("log2e", ⟨1442695040888963407359924681001892137, -36⟩)]

/-- The declaration of `f` with the parameters and arguments `head`, for vectors of the type `dtype`
with `width` lanes: the lane `i` of the result is `lane`. A type that does not meet `fits` fails in
the function, and with `floats` one without fractions does not fit the call. -/
def laneWiseSource (f : Name) (head : String) (lane : String) (fits : List String := []) (floats : Bool := false) : String :=
  s!"\ndef {f}{head} -> SIMD[dtype, width]{if floats then " where dtype.is_floating_point()" else ""}:\n" ++
  String.join (fits.map (s!"    comptime assert {·}\n")) ++
  s!"    var result = SIMD[dtype, width](0)\n    for i in range(Int(width)):\n        result[i] = {lane}\n    return result\n"

/-- `iota`: the numbers that follow `offset`. For a place in memory they are written a register at a
time, each as its place in the register more than the first number there, which is rounded before, and what does
not fill a register one by one. Only for floating-point numbers does that make a difference. -/
def iotaSource : String :=
  laneWiseSource "iota" "[dtype: DType, width: Int](offset: Scalar[dtype] = 0)" "offset if width == 1 else Scalar[dtype](i) + offset" ["dtype != DType.bool"] ++ s!"
def iota[dtype: DType, //](buff: MutPointer[Scalar[dtype], _], len: Int, offset: Int = 0):
    var count = 1
    comptime if dtype == DType.float64:
        count = {registerBytes / 8}
    elif dtype == DType.float32:
        count = {registerBytes / 4}
    elif dtype.is_floating_point():
        count = {registerBytes / 2}
    for i in range(len):
        if i < len // count * count:
            buff.unsafe_offset(i)[] = Scalar[dtype](i % count) + Scalar[dtype](i // count * count + offset)
        else:
            buff.unsafe_offset(i)[] = Scalar[dtype](i + offset)

def iota[dtype: DType, //](span: MutSpan[Scalar[dtype], _], offset: Int = 0):
    iota(span.unsafe_ptr(), len(span), offset)
"

/-- `mulwide` or `mulhi`, the function `f`: the whole product of two numbers, in the type of twice
their width, or its higher half. -/
def wideProductSource (f : Name) : String :=
  let high := f == "mulhi"
  let one (type wide : String) (bits : Nat) := s!"
def {f}(a: {type}, b: {type}) -> {if high then type else wide}:
    return " ++ (if high then s!"{type}(({wide}(a) * {wide}(b)) >> {bits})\n" else s!"{wide}(a) * {wide}(b)\n")
  one "UInt32" "UInt64" 32 ++ one "Int32" "Int64" 32 ++
    if high then one "UInt64" "UInt128" 64 ++ one "Int64" "Int128" 64 else ""

/-- The power of two with the exponent `exponent`, from that of the least number to that of the greatest. -/
def powerSource : String := "
def _libraryPower(exponent: Int) -> Float64:
    var left = abs(exponent)
    var base = 2.0 if exponent > 0 else 0.5
    var result = 1.0
    while left > 0:
        if left % 2 == 1:
            result *= base
        base *= base
        left = left // 2
    return result
"

/-- The exponent of a number, as if each had a first bit that is set. -/
def exponentSource : String := "
def _libraryExponent(value: Float64) -> Int:
    var x = abs(value)
    var below = 1023
    if x < 1e-300:
        x *= 18014398509481984.0
        below = 1077
    return Int(x.to_bits() >> 52) - below
"

/-- `ulp`: how far the next number is from each lane, away from zero, and for the greatest
number the one before it. -/
def ulpSource : String := "
def _libraryUlp(value: Float64, digits: Int, least: Int) -> Float64:
    var x = abs(value)
    if not x <= Float64.max_finite:
        return x
    return _libraryPower((least if x == 0 else max(_libraryExponent(x), least)) - digits)
" ++ laneWiseSource "ulp" "[dtype: DType, width: SIMDLength, //](x: SIMD[dtype, width])"
    "Scalar[dtype](_libraryUlp(Float64(x[i]), 52 if dtype == DType.float64 else 23, -1022 if dtype == DType.float64 else -126))"
    ["dtype == DType.float32 or dtype == DType.float64"] true

/-- `logb`: the exponent of each lane. -/
def logbSource : String := "
def _libraryLogb(value: Float64) -> Float64:
    var x = abs(value)
    if not x <= Float64.max_finite:
        return x
    return -Float64.MAX if x == 0 else Float64(_libraryExponent(x))
" ++ laneWiseSource "logb" "[dtype: DType, width: SIMDLength, //](x: SIMD[dtype, width])"
    "Scalar[dtype](_libraryLogb(Float64(x[i])))" (floats := true)

/-- `scalb`: each lane of `arg0` times the power of two of that lane of `arg1`, rounded once. Where
it takes several steps, only the last one is not exact, or the result is zero. -/
def scalbSource : String := "
def _libraryScalb(value: Float64, power: Float64) -> Float64:
    var x = value
    if x != x or power != power:
        return x + power
    if not abs(power) <= Float64.max_finite:
        return x * power if power > 0 else x / -power
    if abs(power) < 9007199254740992.0 and Float64(Int(power)) != power:
        return Float64.MAX - Float64.MAX
    var left = Int(min(max(power, -5000.0), 5000.0))
    while left > 1023:
        x *= _libraryPower(1023)
        left -= 1023
    while left < -1022:
        x *= _libraryPower(-969)
        left += 969
    return x * _libraryPower(left)
" ++ laneWiseSource "scalb" "[dtype: DType, width: SIMDLength, //](arg0: SIMD[dtype, width], arg1: SIMD[dtype, width])"
    "Scalar[dtype](_libraryScalb(Float64(arg0[i]), Float64(arg1[i])))" (floats := true)

/-- `recip`: one divided by each lane. -/
def recipSource : String := "
def recip[dtype: DType, width: SIMDLength, //](x: SIMD[dtype, width]) -> SIMD[dtype, width]:
    comptime assert dtype.is_floating_point()
    return 1 / x
"

/-- `polynomial_evaluate`: from the last coefficient, each step times `x` and plus the one before, rounded
once. -/
def polynomialSource : String := "
def polynomial_evaluate[dtype: DType, width: SIMDLength, //, coefficients: List[Scalar[dtype]]](x: SIMD[dtype, width]) -> SIMD[dtype, width]:
    comptime count = len(coefficients)
    comptime assert count > 0
    var known = materialize[coefficients]()
    var result = SIMD[dtype, width](known[count - 1])
    for i in range(count - 1):
        result = result.fma(x, SIMD[dtype, width](known[count - 2 - i]))
    return result
"

/-- The functions of `std.math.uutils`, which read an `Int` as a number without a sign. A division
by zero, whose result nothing says, is outside the subset. -/
def unsignedSources : List (Name × String) :=
  let one (f args result value : String) := (f, s!"
def {f}({args}: Int) -> {result}:
    if {((args.splitOn ", ").getLast?.getD "")} == 0:
        _outside(\"a division by zero of numbers without a sign\")
    return {value}
")
  let quotient (a b : String) := s!"Int(UInt({a}) // UInt({b}))"
  let rest (a b : String) := s!"Int(UInt({a}) % UInt({b}))"
  let both := s!"({quotient "a" "b"}, {rest "a" "b"})"
  let above (a b : String) := s!"{quotient a b} + Int({rest a b} != 0)"
  [one "ufloordiv" "a: Int, b" "Int" (quotient "a" "b"), one "udivmod" "a: Int, b" "Tuple[Int, Int]" both,
   one "udivmod_unchecked" "a: Int, b" "Tuple[Int, Int]" both,
   one "uceildiv" "numerator: Int, denominator" "Int" (above "numerator" "denominator"),
   one "ualign_up" "value: Int, alignment" "Int" s!"({above "value" "alignment"}) * alignment",
   one "ualign_down" "value: Int, alignment" "Int" s!"{quotient "value" "alignment"} * alignment",
   ("umod", "
def umod[dtype: DType, width: SIMDLength, //](a: SIMD[dtype, width], b: SIMD[dtype, width]) -> SIMD[dtype, width]:
    comptime assert dtype.is_integral()
    var result = a
    for i in range(Int(width)):
        var x = a[i]
        var y = b[i]
        if y == 0:
            _outside(\"a division by zero of numbers without a sign\")
        if x >= 0 and y > 0:
            result[i] = x % y
        elif y < 0:
            result[i] = x - y if x < 0 and x >= y else x
        else:
            var rest = x - ((x >> 1) & Scalar[dtype].MAX) // y * 2 * y
            result[i] = rest - y if rest < 0 or rest >= y else rest
    return result
")]

/-- The functions of `std.bit.mask`: every bit of a lane says the same. -/
def maskSources : List (Name × String) :=
  [("is_negative", laneWiseSource "is_negative" "[dtype: DType, width: SIMDLength, //](value: SIMD[dtype, width])"
      "Scalar[dtype](-1) if value[i] < 0 else Scalar[dtype](0)" ["dtype.is_signed() and dtype.is_integral()"]),
   ("splat", "
def splat[width: SIMDLength, //, dtype: DType](value: SIMD[DType.bool, width]) -> SIMD[dtype, width]:
    var result = SIMD[dtype, width](0)
    for i in range(Int(width)):
        if value[i]:
            result[i] = Scalar[dtype](1) if dtype == DType.bool else Scalar[dtype](0) - Scalar[dtype](1)
    return result

def splat(value: Bool) -> Int:
    return -1 if value else 0
")]

/-- `FastDiv`: a divisor with what a division by it takes in its place, a multiplication and two shifts. For
numbers of 8 and 16 bits the product is left out, so that the quotient is right only
for a power of two (`docs/conformance/compiler-bugs/issue-2513-fast-div-small-types.json`). -/
def fastDivSource : String := "
def _libraryUnsigned[dtype: DType]() -> DType:
    if dtype == DType.bool or dtype == DType.int8 or dtype == DType.uint8:
        return DType.uint8
    if dtype == DType.int16 or dtype == DType.uint16 or dtype == DType.float16 or dtype == DType.bfloat16:
        return DType.uint16
    if dtype == DType.int32 or dtype == DType.uint32 or dtype == DType.float32:
        return DType.uint32
    if dtype == DType.int128 or dtype == DType.uint128:
        return DType.uint128
    if dtype == DType.int256 or dtype == DType.uint256:
        return DType.uint256
    return DType.uint64

def _libraryWidth[dtype: DType]() -> Int:
    return 8 if dtype == DType.uint8 else 16 if dtype == DType.uint16 else 32 if dtype == DType.uint32 else 64

struct FastDiv[dtype: DType](TrivialRegisterPassable, Writable):
    comptime uint_type: DType = _libraryUnsigned[Self.dtype]()
    var _div: Scalar[Self.uint_type]
    var _mprime: Scalar[Self.uint_type]
    var _sh1: UInt8
    var _sh2: UInt8
    var _is_pow2: Bool
    var _log2_shift: UInt8

    def __init__(out self, divisor: Int = 1):
        comptime assert Self.uint_type != DType.uint128 and Self.uint_type != DType.uint256
        var bits = _libraryWidth[Self.uint_type]()
        var shift = 0
        while shift < 63 and 1 << shift < divisor:
            shift += 1
        self._div = Scalar[Self.uint_type](divisor)
        self._is_pow2 = divisor > 0 and divisor & (divisor - 1) == 0
        self._log2_shift = UInt8(shift)
        if divisor <= 0 or not self._is_pow2 and bits < 64 and divisor >> bits != 0:
            _outside(\"a divisor that its type does not hold\")
        if self._is_pow2:
            self._mprime = 0
            self._sh1 = 0
            self._sh2 = 0
        else:
            var above = (UInt128(1) << UInt128(shift)) - UInt128(divisor)
            self._mprime = Scalar[Self.uint_type]((above << UInt128(bits)) // UInt128(divisor) + 1)
            self._sh1 = 1
            self._sh2 = UInt8(shift - 1)

    def __rtruediv__(self, other: Scalar[Self.uint_type]) -> Scalar[Self.uint_type]:
        if self._is_pow2:
            if Int(self._log2_shift) >= _libraryWidth[Self.uint_type]():
                _outside(\"a divisor that its type does not hold\")
            return other >> Scalar[Self.uint_type](self._log2_shift)
        var high = Scalar[Self.uint_type](0)
        comptime if Self.uint_type == DType.uint32 or Self.uint_type == DType.uint64:
            high = Scalar[Self.uint_type]((UInt128(self._mprime) * UInt128(other)) >> UInt128(_libraryWidth[Self.uint_type]()))
        return (high + ((other - high) >> Scalar[Self.uint_type](self._sh1))) >> Scalar[Self.uint_type](self._sh2)

    def __rmod__(self, other: Scalar[Self.uint_type]) -> Scalar[Self.uint_type]:
        return other - other / self * self._div

    def write_to(self, mut writer: Some[Writer]):
        writer.write(\"div: \", self._div, \"\\nmprime: \", self._mprime, \"\\nsh1: \", self._sh1, \"\\nsh2: \", self._sh2)
        writer.write(\"\\nis_pow2: \", self._is_pow2, \"\\nlog2_shift: \", self._log2_shift, \"\\n\")
"

/-- The texts of `numberHelperNames`. -/
def numberHelperSources : List (Name × String) :=
  [("iota", iotaSource), ("mulhi", wideProductSource "mulhi"), ("mulwide", wideProductSource "mulwide"),
   ("ulp", ulpSource), ("logb", logbSource), ("scalb", scalbSource), ("recip", recipSource),
   ("polynomial_evaluate", polynomialSource), ("FastDiv", fastDivSource)] ++ unsignedSources ++ maskSources

/-- The texts that those of the names `asked` share. -/
def sharedNumberSources (asked : List Name) : List String :=
  (if asked.any ["ulp", "scalb"].contains then [powerSource] else []) ++
    if asked.any ["ulp", "logb"].contains then [exponentSource] else []

end MojoGrimoire.Parse
