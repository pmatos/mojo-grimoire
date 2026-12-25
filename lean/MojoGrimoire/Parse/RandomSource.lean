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

/-- `seed`. The clock has no meaning here. -/
def seedSource : String := "
def seed():
    _outside(\"a seed from the clock\")
def seed(a: Int):
    _randomSeed(a)
"

/-- `random_ui64`, `random_si64` and `random_float64`. A number from 0 up to
`n`, which is not included, is what a draw leaves when it is divided by `n`; the
least draws are thrown away, so that each result is as likely as another. With
all of the numbers to choose from, the draw is the result. For `random_float64`
the difference of the bounds can be too great, and the product is then made of
two. -/
def drawSource : String := "
def _randomBelow(n: UInt64) -> UInt64:
    while True:
        var v = _randomWord()
        if v >= (0 - n) % n:
            return v % n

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

/-- The types of the elements that `randint` and `rand` can fill. -/
def filledTypes : List String :=
  ["Int", "UInt", "Int8", "UInt8", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64", "Float16", "Float32", "Float64"]

/-- `randint` for elements of the integer type `t`, which draws a number of 64
bits and keeps its low bits. -/
def randintSource (t : String) : String :=
  let (draw, wide) := if t.startsWith "U" then ("random_ui64", "UInt64") else ("random_si64", "Int64")
  s!"
def randint(span: MutSpan[{t}, _], low: Int, high: Int):
    for i in range(len(span)):
        span[i] = {t}({draw}({wide}(low), {wide}(high)))
"

/-- `rand` for elements of the type `t`. -/
def randSource (t : String) : String :=
  let head := s!"
def rand(span: MutSpan[{t}, _], *, min: Float64 = 0, max: Float64 = 1, int_scale: Optional[Int] = None):
"
  if t.startsWith "F" then head ++ s!"    for i in range(len(span)):
        span[i] = {t}(_randomScaled(random_float64(min, max), int_scale))
" else
  let (draw, wide) := if t.startsWith "U" then ("random_ui64", "UInt64") else ("random_si64", "Int64")
  head ++ s!"    var low = _randomBound(min, Float64({t}.MIN))
    var high = _randomBound(max, Float64({t}.MIN))
    comptime least = {wide}({t}.MIN)
    comptime most = {wide}({t}.MAX)
    var first = {wide}(low)
    var last = {wide}(high)
    if first < least: first = least
    if last > most: last = most
    for i in range(len(span)):
        span[i] = {t}({draw}(first, last))
"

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

/-- The declarations for the names `asked` of `randomNames`. -/
def randomSource (asked : List Name) : List String :=
  let has (xs : List Name) := asked.any xs.contains
  let filled := if has ["randn"] then filledTypes else []
  (if has ["seed"] then [seedSource] else []) ++
  (if has ["random_ui64", "random_si64", "random_float64", "randint", "rand", "shuffle"] then [drawSource] else []) ++
  (if has ["shuffle"] then [shuffleSource] else []) ++
  (if has ["randint"] then (filledTypes.filter (!·.startsWith "F")).map randintSource else []) ++
  (if has ["rand"] then [scaledSource, boundSource] ++ filledTypes.map randSource else []) ++
  (if has ["Random"] then [generatorSource] else []) ++
  filled.map (fun t => s!"
def randn(span: MutSpan[{t}, _], mean: Float64 = 0, standard_deviation: Float64 = 1):
    _outside(\"{normal}\")
") ++
  (if has ["randn_float64"] then [s!"
def randn_float64(mean: Float64 = 0, standard_deviation: Float64 = 1) -> Float64:
    _outside(\"{normal}\")
    return 0
"] else [])
where
  /-- Why there is no such number: the last digits of a logarithm and of a cosine
  are open. -/
  normal : String := "a normally distributed random number"

end MojoGrimoire.Parse
