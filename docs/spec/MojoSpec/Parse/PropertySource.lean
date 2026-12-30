import VersoManual
import MojoGrimoire.Parse.PropertySource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Property tests" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.rngSource
*Rule: `Rng`.* `Rng(seed=s)` is `seed(s)` of `std.random`. An `Rng` holds no
generator of its own: each draws from the one that the program shares, so two of them
take turns with each other and with `random_ui64`. An `Rng` can be moved and not
copied.

- `rand_int(min=a, max=b)`, `rand_uint(min=a, max=b)` and
  `rand_scalar[dtype](min=a, max=b)` of an integer type give $`a` plus an integer
  from 0 to $`b - a`, both included, which is one draw. Without them the bounds are the least and the
  greatest number of the type.
- `rand_scalar` of a floating-point type gives $`a (1 - u) + b u` with a $`u` from 0 up
  to 1, a multiple of $`2^{-53}`. Each step is rounded in `Float64`, and the
  result is converted to the type.
- `rand_bool(true_probability=p)` gives $`u < p`, where $`p` is 0.5 when it is left
  out. With a $`p` below 0 or above 1 it gives `False` or `True` without a draw.
  `rand_scalar[DType.bool]()` is `rand_bool()`.

Each of them raises an error if $`a > b`. If $`a = b` the result is $`a`, without a draw. For an
integer type of more than 64 bits, $`b - a` is not the distance of the bounds: it is
that of their lowest 64 bits, the smaller taken from the larger.
:::

:::readable MojoGrimoire.Parse.strategySource
*Definition: a strategy.* A type is a `Strategy` when it says which values it gives,
`comptime Value`, and has a method `value` that makes one of them with an `Rng`:

```
from std.testing.prop import PropTest, PropTestConfig, Rng, Strategy

@fieldwise_init
struct Evens(Strategy):
    comptime Value = Int
    var top: Int

    def value(mut self, mut rng: Rng) raises -> Int:
        return 2 * rng.rand_int(min=0, max=self.top)

def check(x: Int) raises:
    print(x)

def main() raises:
    PropTest(config=PropTestConfig(runs=3, seed=1)).test(Evens(20), check)
```

This prints `14`, `12` and `6`, each on a line of its own, in every run.
:::

:::readable MojoGrimoire.Parse.vectorStrategySource
*Rule: strategies of numbers.* `SIMD[dtype, n].strategy(min=a, max=b)` gives vectors
whose elements are $`n` times `rand_scalar[dtype](min=a, max=b)`, from the first on.
A number is a vector of one element. So `Int8.strategy()` gives every `Int8`.
:::

:::readable MojoGrimoire.Parse.listStrategySource
*Rule: strategies of lists.* `List[T].strategy(s, min_len=m, max_len=k)` gives lists of
the values that the strategy $`s` gives, whatever `T` is. Making it raises an error
if $`m < 0` or $`m > k`. A $`k` above 100 counts as 100.

A list first gets $`m` values. Then, as long as it has fewer than $`k`, it gets one
more with the probability $`1 - 1 / (1 + (m + k) / 2)`, and the first time that it gets none
ends it.
:::

:::readable MojoGrimoire.Parse.textStrategySource
*Rule: strategies of texts.* `String.strategy(min_len=m, max_len=k)` gives texts whose
number of code points is `rand_int(min=m, max=k)`. The bounds are checked as those of
a list are, and a $`k` above 100 counts as 100, so with an $`m` above 100 `value` raises an error.
Each code point is one `rand_int`: from 0 to 127, from 32 to 126 with
`only_printable=True`, and from 32 to 65535 with `unicode=True`, where a surrogate
is drawn again. `String.ascii_strategy` leaves out `unicode`, and
`String.utf8_strategy` sets it. `Codepoint.strategy` gives single code points in the
same way, but its type is no `Strategy`.
:::

:::readable MojoGrimoire.Parse.propertyTestSource
*Rule: a property test.* `PropTest(config=c).test(s, f)` makes an `Rng` with the seed of
$`c`, and then calls $`f` with a new value of the strategy $`s`, as many times as
`runs` of $`c` says. Each value is moved into the call. A `PropTestConfig` has 100 runs
when none are given, and a seed from the clock, of which this specification does not say which one it is.

An error of $`f` ends the test. `test` then raises an `Error` whose text has the number of
the calls that went well, the seed, and the text of that error. An error of the strategy
leaves `test` as it is.
:::

:::readable MojoGrimoire.Parse.withLibraryName MojoGrimoire.Parse.propertySources
*Definition: the declarations of `std.testing.prop`.* A file has the declarations of the
names that it imports, and may use the other names for its own.
:::

```pins
MojoGrimoire.Parse.propertySources 10249724327683055412

MojoGrimoire.Parse.withLibraryName 6289091147308852158

MojoGrimoire.Parse.propertyTestSource 14771973610457917628

MojoGrimoire.Parse.textStrategySource 6537514461112292510

MojoGrimoire.Parse.listStrategySource 15799609190038473949

MojoGrimoire.Parse.vectorStrategySource 17763012045348393304

MojoGrimoire.Parse.strategySource 17574055614068040897

MojoGrimoire.Parse.rngSource 18285586466472348217
```
