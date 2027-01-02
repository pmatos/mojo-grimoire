import VersoManual
import MojoGrimoire.Parse.VectorMemorySource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Masked and strided memory access: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.vectorMemorySources MojoGrimoire.Parse.eachLaneSource
*Rule: lanes at places of their own.* Seven functions of `std.sys.intrinsics` read or write
the lanes of a vector one by one, for those where the mask $`m` is `True`:

- `masked_load[n](p, m, v)` gives `p[i]` in the lane $`i`, or `v[i]` where $`m` leaves it out.
- `masked_store(x, p, m)` writes `x[i]` to `p[i]`.
- `compressed_store(x, p, m)` writes the lanes that $`m` has side by side, from $`p` on.
- `strided_load[n](p, s, m)` gives `p[i * s]`, or 0 where $`m` leaves the lane out, and
  `strided_store(x, p, s, m)` writes there. Without a mask every lane counts.
- `gather(a, m, v)` and `scatter(x, a, m)` are like the first two, with an address of its own in
  `a[i]`, a number of bytes, for each lane.

Memory is read and written only for the lanes that the mask has, so the others may have any
address. They are written from the first to the last: with a stride of 0, or with one address twice, the last
value stays. For example:

```
from std.sys.intrinsics import masked_load, strided_store

def main():
    var xs: List[Int32] = [1, 2, 3, 4]
    var m: SIMD[DType.bool, 4] = [True, False, True, False]
    print(masked_load[4](xs.unsafe_ptr(), m, SIMD[DType.int32, 4](9)))
    strided_store(SIMD[DType.int32, 2](7, 8), xs.unsafe_ptr(), 3)
    print(xs)
```

This prints `[1, 9, 3, 9]` and `[7, 2, 3, 8]`. `invariant` and `alignment` are promises of the program that change
no result. More than one lane takes an instruction of the machine. So compile-time code that reaches such a
call is `failedEvaluation`, and an instance of `masked_load` or `masked_store` with an alignment
of 0, or of `masked_store` with a value that has another number of lanes than the mask, is `violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.hintSources
*Rule: hints.* `likely(b)`, `unlikely(b)` and `expect[e](x)` give $`b` and $`x` as they are, and say
nothing about which value is the more frequent one. The type of $`x` is that of $`e`, and an instance of `expect` for
any but whole numbers is `violatedConstraint` (`MojoGrimoire.Comptime.isWhole`). `assume(b)` does
nothing when $`b` holds. When it does not, the run has no meaning here.
:::

:::readable MojoGrimoire.Parse.prefetchPartSources MojoGrimoire.Parse.prefetchPartSource MojoGrimoire.Parse.prefetchOptionsSource MojoGrimoire.Parse.intrinsicsSources
*Rule: the options of `prefetch`.* `PrefetchOptions()` says that a program will read the memory soon. It has three
fields, whose types each hold a number, `value`:

- `rw` is a `PrefetchRW`, `read` or `write`;
- `locality` is a `PrefetchLocality`, `none`, `low`, `medium` or `high`, which it is at first;
- `cache` is a `PrefetchCache`, `instruction` or `data`, which it is at first.

Each method, such as `for_write()` or `low_locality()`, gives the options with one field changed. `PrefetchRW` has an
`==` and no `!=`, and the others have neither. Every constant also has its name in capital letters, such as
`PrefetchRW.WRITE`.
:::

```pins
MojoGrimoire.Parse.vectorMemorySources 3636254388561479564

MojoGrimoire.Parse.eachLaneSource 15008059263723712900

MojoGrimoire.Parse.hintSources 3473236728786346329

MojoGrimoire.Parse.prefetchPartSources 1852106127628174699

MojoGrimoire.Parse.prefetchPartSource 712644712028393690

MojoGrimoire.Parse.prefetchOptionsSource 1441706402347944191

MojoGrimoire.Parse.intrinsicsSources 12490164019634079659
```
