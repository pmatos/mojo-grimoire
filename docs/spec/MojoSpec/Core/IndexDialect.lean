import VersoManual
import MojoGrimoire.Core.IndexDialect
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operations on indices: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Core.IndexPhase
*Definition: when an operation is computed.* An operation on indices is computed as the
program runs; where it is written, when its operands are constants; by a function that runs
while the program is built; or in the place of a call of a function with
`@always_inline("builtin")` whose arguments are known. The results differ only in the divisions and in shifts by
64 or more.
:::

:::readable MojoGrimoire.Core.unsignedIndex MojoGrimoire.Core.quotientUp MojoGrimoire.Core.indexBits MojoGrimoire.Core.dividedIndex MojoGrimoire.Core.shiftedIndex
*Definition: division and shifts.* A quotient is rounded towards zero, down, or up. A division
by zero has no result. The smallest index divided by -1 has none as the program runs, and wraps to
itself elsewhere. Neither has a shift by a count outside 0 to 63 as the program runs. While the program is built,
such a shift gives 0, or -1 for a negative index whose sign is copied by a function that runs.
:::

:::readable MojoGrimoire.Core.narrowIndex MojoGrimoire.Core.agreedResult? MojoGrimoire.Core.agreedDivision?
*Definition: agreement with 32 bits.* A result agrees when the same operation on the lowest 32 bits of its operands, read
with their signs, has a result with the same lowest 32 bits. So 2147483648 divided by 2, rounded down, agrees, and divided by 3 it does not.
:::

:::readable MojoGrimoire.Core.wrappedQuotientUp MojoGrimoire.Core.builtQuotientUp MojoGrimoire.Core.inlinedQuotientUp?
*Definition: three ways to round up.*
 * As the program runs, and where constants are written, the quotient is exact, but that of the smallest index by a
   positive number has the wrong sign.
 * In a function that runs while the program is built, it is the quotient rounded towards zero, and 1 more when the remainder is
   positive. That is exact for a positive divisor only: 7 by -2 gives -2, and -7 by -2 gives 3.
 * In the place of a call that is known, it is exact, and has no result when it does not agree with 32 bits. Two
   negative numbers lose their signs first, unless the first is the smallest index.
:::

:::readable MojoGrimoire.Core.indexResult
*Rule: the result of an operation.* `add`, `sub` and `mul` wrap at 64 bits. The letter `s` at
the end of a name reads both operands with their signs, and `u` as unsigned numbers. `divs` and `rems` round towards
zero, `floordivs` rounds down, and `ceildivs` and `ceildivu` round up. `maxs`, `maxu`, `mins` and
`minu` give one of the operands, `and`, `or` and `xor` work bit by bit, `shl` shifts to
the left, and `shrs` and `shru` to the right, with copies of the sign or with zeros.

Some results are not what these words say:
 * `ceildivs` rounds in the three ways above.
 * In the place of a call that is known, `divu`, `remu` and `ceildivu` read their operands with signs, as `divs`, `rems` and
   `ceildivs` do. There `rems`, `remu`, `ceildivs` and `ceildivu` have a result only when it agrees with 32 bits, and `shrs` by 64 or more
   has none.
 * `floordivs` in a function that runs while the program is built has a result only when it agrees with 32 bits.
 * Two quotients whose result fits have none as the program runs: `floordivs` of -9223372036854775807 by -1, and `ceildivs` of
   9223372036854775807 by -1.
:::

:::readable MojoGrimoire.Core.indexOperations MojoGrimoire.Core.foldedOperation MojoGrimoire.Core.keptOperation MojoGrimoire.Core.failedOperation MojoGrimoire.Core.indexOperands? MojoGrimoire.Core.evaluatedOperations
*Definition: the operations.* Twenty operations take two indices. `constant` and `sizeof` take none: they
give an index that is written, and 64. A function with `@always_inline("builtin")` may have any of
them but `maxs`, `maxu`, `mins`, `minu`, `shru` and `sizeof`. Three more names, which no program can
write, stand for an index that is known, and for an operation that is known to have no result.
:::

:::readable MojoGrimoire.Core.noIndexReport MojoGrimoire.Core.noIndexResult
*Definition: a run without a result.* A run that reaches an operation where it has no result has no
meaning here.
:::

```pins
MojoGrimoire.Core.IndexPhase 15180427489336724441

MojoGrimoire.Core.unsignedIndex 8867307135327292989

MojoGrimoire.Core.quotientUp 1837463093554220184

MojoGrimoire.Core.indexBits 13548598734921147900

MojoGrimoire.Core.narrowIndex 13084916163333978696

MojoGrimoire.Core.agreedResult? 8662107020041239985

MojoGrimoire.Core.agreedDivision? 5202142654171955974

MojoGrimoire.Core.wrappedQuotientUp 9933383587429279622

MojoGrimoire.Core.builtQuotientUp 720614964881635900

MojoGrimoire.Core.inlinedQuotientUp? 10271130847928572378

MojoGrimoire.Core.dividedIndex 2880053009142562544

MojoGrimoire.Core.shiftedIndex 5255909203555542767

MojoGrimoire.Core.indexResult 8819148121014917019

MojoGrimoire.Core.indexOperations 2592186785644835785

MojoGrimoire.Core.foldedOperation 7757590270115876476

MojoGrimoire.Core.keptOperation 13555769751989223549

MojoGrimoire.Core.failedOperation 9597579093634355349

MojoGrimoire.Core.indexOperands? 3381674890409374658

MojoGrimoire.Core.evaluatedOperations 3516472656741047781

MojoGrimoire.Core.noIndexReport 10974140774021845043

MojoGrimoire.Core.noIndexResult 1879822453232234200
```
