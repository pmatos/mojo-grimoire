import MojoGrimoire.Core.Library
import MojoGrimoire.Core.HelperNames

/-!
The random numbers of the library, `std.random` (#2048), as declarations in the
language itself. `_randomWord` draws the next number of 64 bits of the
generator that a program shares, `_randomSeed` sets its key, and `_philoxWord`
is one word of a block (`MojoGrimoire.Core.philox`).

The rule is in `tests/sweep/random/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `seed`, which takes a key from the clock when it is given none. -/
def seedSource : String := "
def seed():
    _randomSeed(perf_counter_ns())
def seed(a: Int):
    _randomSeed(a)
"

/-- A number from 0 up to `n`, which is not included: what a draw leaves when it is
divided by `n`. The least draws are thrown away, so that each result is as likely
as another. -/
def belowSource : String := "
def _randomBelow(n: UInt64) -> UInt64:
    while True:
        var v = _randomWord()
        if v >= (0 - n) % n:
            return v % n
"

/-- `random_ui64`, `random_si64` and `random_float64`. With
all of the numbers to choose from, the draw is the result. For `random_float64`
the difference of the bounds can be too great, and the product is then made of
two. -/
def drawSource : String := "
def random_ui64(min: UInt64, max: UInt64) -> UInt64:
    if min >= max:
        return min
    var n = max - min + 1
    if n == 0:
        return _randomWord()
    return min + _randomBelow(n)

def random_si64(min: Int64, max: Int64) -> Int64:
    if min >= max:
        return min
    var n = UInt64(max) - UInt64(min) + 1
    if n == 0:
        return Int64(_randomWord())
    return Int64(UInt64(min) + _randomBelow(n))

def random_float64(min: Float64 = 0, max: Float64 = 1) -> Float64:
    var part = Float64(_randomWord() >> 11) * 1.1102230246251565404236316680908203125E-16
    if max - min > 1.7976931348623157e308:
        return (min + part * max) - part * min
    return min + part * (max - min)
"

/-- `shuffle`. -/
def shuffleSource : String := "
def shuffle[T: Copyable](mut list: List[T]):
    for i in reversed(range(1, len(list))):
        var j = Int(random_ui64(0, UInt64(i)))
        if i != j:
            list.swap_elements(i, j)
"

/-- What `rand` does to a number: it is rounded down to a multiple of 2 to the
power of minus `int_scale`. -/
def scaledSource : String := "
def _randomScaled(x: Float64, int_scale: Optional[Int]) -> Float64:
    if not int_scale or int_scale.value() < 0:
        return x
    if int_scale.value() > 62:
        _outside(\"a scale of more than 62 bits\")
    var scale = Float64(Int64(1) << Int64(int_scale.value()))
    var y = x * scale
    if y < 4503599627370496.0 and y > -4503599627370496.0:
        var whole = Float64(Int64(y))
        if whole > y:
            whole -= 1
        y = whole
    return y / scale
"

/-- A bound that `rand` takes for integers, without its fraction. -/
def boundSource : String := "
def _randomBound(x: Float64, least: Float64) -> Int64:
    if not (x > -9223372036854775808.0 and x < 9223372036854775808.0 and (x > -1 or least < 0)):
        _outside(\"a bound that is no number of the type\")
    return Int64(x)
"

/-- The two declarations of `f`, one of the functions that fill numbers of the type
`dtype`: the elements of a view, and `size` of them behind a pointer. Its other
parameters are `more`, with the condition `claim`, and each element is `element`. -/
def fillSource (f more claim element : String) : String := s!"
def {f}[dtype: DType](span: MutSpan[Scalar[dtype], _], {more}){claim}:
    for i in range(len(span)):
        span[i] = {element}

def {f}[dtype: DType](ptr: MutPointer[Scalar[dtype], _], size: Int, {more}){claim}:
    for i in range(size):
        ptr[unsafe_offset=i] = {element}
"

/-- `randint`, which draws a number of 64 bits and keeps the low bits that the type
has. -/
def randintSource : String := "
def _randomWhole[dtype: DType](low: Int, high: Int) -> Scalar[dtype]:
    comptime if dtype.is_signed():
        return Scalar[dtype](random_si64(Int64(low), Int64(high)))
    else:
        return Scalar[dtype](random_ui64(UInt64(low), UInt64(high)))
" ++ fillSource "randint" "low: Int, high: Int" " where dtype.is_integral()" "_randomWhole[dtype](low, high)"

/-- `rand`. An integer type of more than 64 bits has none of its bounds among the
numbers that are drawn. -/
def randSource : String := "
def _randomElement[dtype: DType](min: Float64, max: Float64, int_scale: Optional[Int]) -> Scalar[dtype]:
    comptime if dtype.is_floating_point():
        return Scalar[dtype](_randomScaled(random_float64(min, max), int_scale))
    else:
        comptime least: Float64 = 0.0 if dtype.is_unsigned() else -1.0
        var low = _randomBound(min, least)
        var high = _randomBound(max, least)
        comptime if dtype.is_signed():
            var first = low
            var last = high
            comptime if dtype != DType.int128 and dtype != DType.int256:
                if first < Int64(Scalar[dtype].MIN): first = Int64(Scalar[dtype].MIN)
                if last > Int64(Scalar[dtype].MAX): last = Int64(Scalar[dtype].MAX)
            return Scalar[dtype](random_si64(first, last))
        else:
            var first = UInt64(low)
            var last = UInt64(high)
            comptime if dtype != DType.uint128 and dtype != DType.uint256:
                if last > UInt64(Scalar[dtype].MAX): last = UInt64(Scalar[dtype].MAX)
            return Scalar[dtype](random_ui64(first, last))
" ++ fillSource "rand" "/, *, min: Float64 = 0, max: Float64 = 1, int_scale: Optional[Int] = None" ""
  "_randomElement[dtype](min, max, int_scale)"

/-- A normally distributed number, from two draws (Box and Muller). The last digit of
a cosine in double precision can be open. Then the number is known if it is the
same for the numbers next to that cosine, as it is after a conversion to a shorter
type. -/
def normalSource : String := "
def _randomNormal[dtype: DType](mean: Float64, deviation: Float64) -> Scalar[dtype]:
    var u = random_float64()
    var angle = 6.283185307179586 * random_float64()
    var length = deviation * _randomSqrt(-2 * _randomLog(u))
    var cosine = _randomNearCos(angle)
    var result = Scalar[dtype](mean + length * cosine)
    if not _randomHasCos(angle):
        var below = Scalar[dtype](mean + length * _randomNext(cosine, -2))
        var above = Scalar[dtype](mean + length * _randomNext(cosine, 2))
        if result != below or result != above:
            _outside(\"a normally distributed number whose last digit the library of the machine decides\")
    return result

def randn_float64(mean: Float64 = 0, standard_deviation: Float64 = 1) -> Float64:
    return _randomNormal[DType.float64](mean, standard_deviation)
"

/-- The hidden calls of the texts here that are functions of numbers, with their names
(`numberCall?`) and whether they are in double precision. -/
def randomNumberCalls : List (Name × Name × Bool) :=
  [("$randomSqrt", "sqrt", true), ("$randomLog", "log", true), ("$randomNearCos", "nearcos", true),
   ("$randomHasCos", "hascos", true), ("$randomNext", "next", true), ("$randomRoot32", "sqrt", false),
   ("$randomLog32", "log", false), ("$randomSin32", "sin", false), ("$randomCos32", "cos", false),
   ("$randomFma32", "fma", false)]

/-- `Random`: a key and a counter of 128 bits. -/
def generatorSource : String := "
struct Random[rounds: Int = 10](Copyable):
    var _key: UInt64
    var _low: UInt64
    var _high: UInt64
    def __init__(out self, *, seed: UInt64 = 67280421310721, subsequence: UInt64 = 0, offset: UInt64 = 0):
        self._key = seed
        self._low = offset
        self._high = subsequence
    def _word(self, i: Int) -> UInt32:
        return _philoxWord(self._key, self._low, self._high, Self.rounds, i)
    def step(mut self) -> SIMD[DType.uint32, 4]:
        var result = SIMD[DType.uint32, 4](self._word(0), self._word(1), self._word(2), self._word(3))
        self._low += 1
        if self._low == 0:
            self._high += 1
        return result
    def step_uniform(mut self) -> SIMD[DType.float32, 4]:
        return (self.step() & 0x7FFFFFFF).cast[DType.float32]() * Float32(4.656612595521636421835864894092082977294921875E-10)
    def step_uniform_unbiased(mut self) -> SIMD[DType.float32, 4]:
        var words = self.step().cast[DType.float32]().cast[DType.float64]()
        return (words * 2.3283064365386962890625E-10 + 1.16415321826934814453125E-10).cast[DType.float32]()
"

/-- `NormalRandom`: a generator of normally distributed numbers in single precision,
whose every digit is known. -/
def normalGeneratorSource : String := "
struct NormalRandom[rounds: Int = 10](Copyable):
    var _generator: Random[Self.rounds]
    def __init__(out self, *, seed: UInt64 = 67280421310721, subsequence: UInt64 = 0, offset: UInt64 = 0):
        self._generator = Random[Self.rounds](seed=seed, subsequence=subsequence, offset=offset)
    def step_normal(mut self, mean: Float32 = 0, stddev: Float32 = 1) -> SIMD[DType.float32, 8]:
        var u = 1 - self._generator.step_uniform()
        var v = 1 - self._generator.step_uniform()
        var result = SIMD[DType.float32, 8]()
        for i in range(4):
            var length = _randomRoot32(-2 * _randomLog32(u[i]))
            var angle = Float32(6.2831855) * v[i]
            result[i] = length * _randomCos32(angle) * stddev + mean
            result[i + 4] = length * _randomSin32(angle) * stddev + mean
        return result
    def step_normal_4(mut self, mean: Float32 = 0, stddev: Float32 = 1) -> SIMD[DType.float32, 4]:
        var words = self._generator.step().cast[DType.float32]()
        var result = SIMD[DType.float32, 4]()
        for i in range(0, 4, 2):
            var u = _randomFma32(words[i], 2.3283064365386962890625E-10, 1.16415321826934814453125E-10)
            var length = _randomRoot32(-2 * _randomLog32(u))
            var angle = _randomFma32(words[i + 1], 1.46291811997656395760714076459407806396484375E-9,
                7.31459059988281978803570382297039031982421875E-10)
            result[i] = length * _randomSin32(angle) * stddev + mean
            result[i + 1] = length * _randomCos32(angle) * stddev + mean
        return result
"

/-- The declarations for the names `asked` of `randomNames`. -/
def randomSource (asked : List Name) : List String :=
  let has (xs : List Name) := asked.any xs.contains
  let normal := has ["randn", "randn_float64"]
  let numbers := ["random_ui64", "random_si64", "random_float64", "randint", "rand", "shuffle"]
  (if has ["seed"] then [seedSource] else []) ++
  (if normal || has numbers then [belowSource, drawSource] else []) ++
  (if has ["shuffle"] then [shuffleSource] else []) ++
  (if has ["randint"] then [randintSource] else []) ++
  (if has ["rand"] then [scaledSource, boundSource, randSource] else []) ++
  (if has ["Random", "NormalRandom"] then [generatorSource] else []) ++
  (if has ["NormalRandom"] then [normalGeneratorSource] else []) ++
  (if normal then [normalSource] else []) ++
  (if has ["randn"] then
    [fillSource "randn" "mean: Float64 = 0, standard_deviation: Float64 = 1" ""
      "_randomNormal[dtype](mean, standard_deviation)"] else [])

end MojoGrimoire.Parse
