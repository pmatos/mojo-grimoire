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
`@always_inline("builtin")` whose arguments are known. The results differ only at the ends of
the 64 bits.
:::

:::readable MojoGrimoire.Core.unsignedIndex MojoGrimoire.Core.quotientUp MojoGrimoire.Core.indexBits MojoGrimoire.Core.runningQuotientUp MojoGrimoire.Core.dividedIndex MojoGrimoire.Core.shiftedIndex
*Definition: division and shifts.* A quotient is rounded towards zero, down, or up. A division
by zero has no result. The smallest index divided by -1 has none as the program runs, and wraps to
itself elsewhere. Neither has a shift by a count outside 0 to 63 as the program runs. While the program is built,
such a shift gives 0, or -1 for a negative index whose sign is copied.
:::

:::readable MojoGrimoire.Core.indexResult
*Rule: the result of an operation.* `add`, `sub` and `mul` wrap at 64 bits. The letter `s` at
the end of a name reads both operands with their signs, and `u` as unsigned numbers. `divs` and `rems` round towards
zero, `floordivs` rounds down, and `ceildivs` and `ceildivu` round up. `maxs`, `maxu`, `mins` and
`minu` give one of the operands, `and`, `or` and `xor` work bit by bit, `shl` shifts to
the left, and `shrs` and `shru` to the right, with copies of the sign or with zeros.

Three results are not what these words say. `ceildivs` of the smallest index by a positive number has the
wrong sign unless a function computes it while the program is built. In the place of a call that is known, `divu`, `remu`
and `ceildivu` read their operands with signs. And two quotients whose result fits have none
as the program runs: `floordivs` of -9223372036854775807 by -1, and `ceildivs` of 9223372036854775807 by -1.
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
MojoGrimoire.Core.IndexPhase 15829964894610785562

MojoGrimoire.Core.unsignedIndex 8867307135327292989

MojoGrimoire.Core.quotientUp 1837463093554220184

MojoGrimoire.Core.indexBits 13548598734921147900

MojoGrimoire.Core.runningQuotientUp 8247412832781366049

MojoGrimoire.Core.dividedIndex 2880053009142562544

MojoGrimoire.Core.shiftedIndex 5255909203555542767

MojoGrimoire.Core.indexResult 9819750681859402510

MojoGrimoire.Core.indexOperations 2592186785644835785

MojoGrimoire.Core.foldedOperation 7757590270115876476

MojoGrimoire.Core.keptOperation 13555769751989223549

MojoGrimoire.Core.failedOperation 9597579093634355349

MojoGrimoire.Core.indexOperands? 3381674890409374658

MojoGrimoire.Core.evaluatedOperations 3516472656741047781

MojoGrimoire.Core.noIndexReport 10974140774021845043

MojoGrimoire.Core.noIndexResult 1879822453232234200
```
