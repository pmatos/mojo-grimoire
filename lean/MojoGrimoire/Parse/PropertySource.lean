import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.RandomSource

/-!
The text of `std.testing.prop` in the language itself (#2508), for a program
that imports a name of it (`MojoGrimoire.Parse.withBuildSources`): a generator
of random values, the strategies that say which values to draw, and `PropTest`,
which calls a function with many of them. The rules are in
`tests/sweep/property-tests/README.md` and
`tests/sweep/property-tests-strategies/README.md`.

An `Rng` holds nothing. Making one seeds the generator that the program shares
(`MojoGrimoire.Parse.randomSource`), and every draw is one of that generator.

`Int8.strategy(…)` and its like are methods that the library gives its types by
extensions, so a file has them only where it sees these
(`MojoGrimoire.Parse.ShownExtensions`). Such a call stands for one of a function
here (`strategyFunctions`).

Every name that a program can import ends in `_` here, and loses the `_` in a
program that imports it. The others, and those that start with `_strategyOf`,
become names that no program writes (`MojoGrimoire.Parse.unwrittenName`). A
parameter in brackets keeps its plain name: it hides what the program declares
under it (`MojoGrimoire.Comptime.isParamOf`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The generator. A number of more than 64 bits lies as far above the least one
as the low 64 bits of the bounds are apart, which the compiler does too.
`_next(n)` is a number from 0 to `n`, and `_xoshiro_float()` one from 0 up to 1,
which is not included. -/
def rngSource : String := r#"
struct Rng_(Movable):
    def __init__(out self, *, seed: Int):
        _randomSeed(seed)

    def _next(mut self, max: UInt64 = UInt64.MAX) -> UInt64:
        if max == 0:
            return 0
        if max == UInt64.MAX:
            return _randomWord()
        return _randomBelow(max + 1)

    def _xoshiro_float(mut self) -> Float64:
        return Float64(self._next() >> 11) * 1.1102230246251565404236316680908203125E-16

    def rand_bool(mut self, *, true_probability: Float64 = 0.5) raises -> Bool:
        if true_probability < 0:
            return False
        if true_probability > 1:
            return True
        return self._xoshiro_float() < true_probability

    def rand_int(mut self, *, min: Int = Int.MIN, max: Int = Int.MAX) raises -> Int:
        if min > max:
            raise Error("invalid min/max")
        return Int(UInt64(min) + self._next(UInt64(max) - UInt64(min)))

    def rand_uint(mut self, *, min: UInt = 0, max: UInt = UInt.MAX) raises -> UInt:
        if min > max:
            raise Error("invalid min/max")
        return UInt(UInt64(min) + self._next(UInt64(max) - UInt64(min)))

    def rand_scalar[dtype: DType](mut self, *, min: Scalar[dtype] = Scalar[dtype].MIN_FINITE, max: Scalar[dtype] = Scalar[dtype].MAX_FINITE) raises -> Scalar[dtype]:
        if min > max:
            raise Error("invalid min/max")
        if min == max:
            return min
        comptime if dtype == DType.bool:
            return Scalar[dtype](self.rand_bool())
        elif dtype.is_floating_point():
            var part = self._xoshiro_float()
            return Scalar[dtype](Float64(min) * (1 - part) + Float64(max) * part)
        else:
            var low = min.cast[DType.uint64]()
            var high = max.cast[DType.uint64]()
            comptime if dtype == DType.int128 or dtype == DType.uint128 or dtype == DType.int256 or dtype == DType.uint256:
                if low > high:
                    swap(low, high)
            return min + Scalar[dtype](self._next(high - low))
"#

/-- What a strategy is. -/
def strategySource : String := r#"
trait Strategy_(Deinitable, Movable):
    comptime Value: Copyable & Deinitable

    def value(mut self, mut rng: Rng_) raises -> Self.Value:
        ...
"#

/-- The strategy of vectors, and so of numbers. -/
def vectorStrategySource : String := r#"
struct _SIMDStrategy_[dtype: DType, size: Int](Strategy_):
    comptime Value = SIMD[Self.dtype, Self.size]
    var _min: Scalar[Self.dtype]
    var _max: Scalar[Self.dtype]

    def __init__(out self, *, min: Scalar[Self.dtype] = Scalar[Self.dtype].MIN_FINITE, max: Scalar[Self.dtype] = Scalar[Self.dtype].MAX_FINITE):
        self._min = min
        self._max = max

    def value(mut self, mut rng: Rng_) raises -> Self.Value:
        var result = SIMD[Self.dtype, Self.size]()
        for i in range(Self.size):
            result[i] = rng.rand_scalar[Self.dtype](min=self._min, max=self._max)
        return result

def _strategyOfVector[dtype: DType, size: Int](*, min: Scalar[dtype] = Scalar[dtype].MIN_FINITE, max: Scalar[dtype] = Scalar[dtype].MAX_FINITE) -> _SIMDStrategy_[dtype, size]:
    return _SIMDStrategy_[dtype, size](min=min, max=max)

def _strategyOfScalar[dtype: DType](*, min: Scalar[dtype] = Scalar[dtype].MIN_FINITE, max: Scalar[dtype] = Scalar[dtype].MAX_FINITE) -> _SIMDStrategy_[dtype, 1]:
    return _SIMDStrategy_[dtype, 1](min=min, max=max)
"#

/-- The strategy of lists. Each value after the first `min_len` is there with a
probability that makes the middle of the two lengths the mean. -/
def listStrategySource : String := r#"
struct _ListStrategy_[T: Strategy_](Strategy_):
    comptime Value = List[Self.T.Value]
    var _strategy: Self.T
    var _min_len: Int
    var _max_len: Int

    def __init__(out self, var strategy: Self.T, *, min_len: Int = 0, max_len: Int = Int.MAX) raises:
        if min_len < 0 or min_len > max_len:
            raise Error("Invalid min/max for list length")
        self._strategy = strategy^
        self._min_len = min_len
        self._max_len = min(max_len, 100)

    def value(mut self, mut rng: Rng_) raises -> Self.Value:
        var result = List[Self.T.Value](capacity=self._min_len)
        for _ in range(self._min_len):
            result.append(self._strategy.value(rng))
        var more = 1 - 1 / (1 + Float64(self._min_len + self._max_len) / 2)
        while len(result) < self._max_len and rng.rand_bool(true_probability=more):
            result.append(self._strategy.value(rng))
        return result^

def _strategyOfList[T: Strategy_](var strategy: T, *, min_len: Int = 0, max_len: Int = Int.MAX) raises -> _ListStrategy_[T]:
    return _ListStrategy_[T](strategy^, min_len=min_len, max_len=max_len)
"#

/-- The strategies of texts and of code points. -/
def textStrategySource : String := r#"
struct _CodepointStrategy_(Movable):
    var unicode: Bool
    var only_printable: Bool

    def __init__(out self, *, unicode: Bool = False, only_printable: Bool = False):
        self.unicode = unicode
        self.only_printable = only_printable

    def value(mut self, mut rng: Rng_) raises -> Codepoint:
        while True:
            var n = 0
            if self.unicode:
                n = rng.rand_int(min=32, max=65535)
            elif self.only_printable:
                n = rng.rand_int(min=32, max=126)
            else:
                n = rng.rand_int(min=0, max=127)
            if n < 0xD800 or n > 0xDFFF:
                return Codepoint.from_u32(UInt32(n)).value()

struct _StringStrategy_(Strategy_):
    comptime Value = String
    var min_len: Int
    var max_len: Int
    var unicode: Bool
    var only_printable: Bool

    def __init__(out self, *, min_len: Int = 0, max_len: Int = Int.MAX, unicode: Bool = False, only_printable: Bool = False) raises:
        if min_len < 0 or min_len > max_len:
            raise Error("Invalid min/max for string length")
        self.min_len = min_len
        self.max_len = min(max_len, 100)
        self.unicode = unicode
        self.only_printable = only_printable

    def value(mut self, mut rng: Rng_) raises -> String:
        var result = String()
        var codepoints = _CodepointStrategy_(unicode=self.unicode, only_printable=self.only_printable)
        for _ in range(rng.rand_int(min=self.min_len, max=self.max_len)):
            result += String(codepoints.value(rng))
        return result^

def _strategyOfCodepoint(*, unicode: Bool = False, only_printable: Bool = False) -> _CodepointStrategy_:
    return _CodepointStrategy_(unicode=unicode, only_printable=only_printable)

def _strategyOfText(*, min_len: Int = 0, max_len: Int = Int.MAX, unicode: Bool = False, only_printable: Bool = False) raises -> _StringStrategy_:
    return _StringStrategy_(min_len=min_len, max_len=max_len, unicode=unicode, only_printable=only_printable)

def _strategyOfAscii(*, min_len: Int = 0, max_len: Int = Int.MAX, only_printable: Bool = False) raises -> _StringStrategy_:
    return _StringStrategy_(min_len=min_len, max_len=max_len, only_printable=only_printable)

def _strategyOfUtf8(*, min_len: Int = 0, max_len: Int = Int.MAX) raises -> _StringStrategy_:
    return _StringStrategy_(min_len=min_len, max_len=max_len, unicode=True)
"#

/-- The test, its configuration and its error. A configuration reads the clock
also when it is given a seed, so it is never made at compile time. -/
def propertyTestSource : String := r#"
struct PropTestConfig_(Copyable):
    var runs: Int
    var seed: Int

    def __init__(out self, *, runs: Int = 100, seed: Optional[Int] = None):
        var now = Int(perf_counter_ns())
        self.runs = runs
        self.seed = seed.value() if seed else now

struct _PropTestError_(Copyable, Writable):
    var runs: Int
    var seed: Int
    var error: Error

    def __init__(out self, *, runs: Int, seed: Int, var error: Error = Error()):
        self.runs = runs
        self.seed = seed
        self.error = error^

    def write_to(self, mut writer: Some[Writer]):
        writer.write("PropTestError: \n\tRuns: ", self.runs, "\n\tSeed: ", self.seed, "\n\tError: ", self.error)

struct PropTest_(Movable):
    var _config: PropTestConfig_

    def __init__(out self):
        self._config = PropTestConfig_()

    def __init__(out self, *, var config: PropTestConfig_):
        self._config = config^

    def test[S: Strategy_, F: def(var S.Value) raises -> None](self, var strategy: S, f: F) raises:
        var rng = Rng_(seed=self._config.seed)
        for i in range(self._config.runs):
            var value = strategy.value(rng)
            try:
                f(value^)
            except e:
                raise Error(_PropTestError_(runs=i, seed=self._config.seed, error=e^))
"#

/-- The text `text` with the name `x` for each use of `x_`. -/
def withLibraryName (text : String) (x : Name) : String :=
  match text.splitOn (x ++ "_") with
  | [] => text
  | p :: ps => (ps.foldl (init := (p, p)) fun (all, last) q =>
      let inside := last.toList.getLast?.any fun c => c.isAlphanum || c == '_'
      (all ++ (if inside then x ++ "_" else x) ++ q, q)).1

/-- The texts for the names among `imported` that `std.testing.prop` has. -/
def propertySources (imported : List Name) : List String :=
  let asked := imported.filter propertyNames.contains
  if asked.isEmpty then [] else
  let has (x : Name) (text : String) := if asked.contains x then [text] else []
  let tests := ["PropTest", "PropTestConfig", "_PropTestError"].any asked.contains
  let texts := [rngSource, strategySource] ++ has "_SIMDStrategy" vectorStrategySource ++
    has "_ListStrategy" listStrategySource ++ has "_StringStrategy" textStrategySource ++
    if tests then [propertyTestSource] else []
  belowSource :: texts.map fun text => asked.foldl withLibraryName text

end MojoGrimoire.Parse
