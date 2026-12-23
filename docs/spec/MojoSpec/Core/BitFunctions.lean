import VersoManual
import MojoGrimoire.Core.BitFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of the bits of an integer" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.ScalarInt.pattern MojoGrimoire.Core.bitLength MojoGrimoire.Core.ScalarInt.leadingZeros MojoGrimoire.Core.ScalarInt.trailingZeros MojoGrimoire.Core.ScalarInt.ones MojoGrimoire.Core.ScalarInt.bitWidth
*Definition: counts of bits.* Let $`w` be the width of the type of $`x` and
$`u` its bits read as a number without a sign.
$`\mathit{leadingZeros}(x)` counts the zeros above the highest 1 of $`u`, and
$`\mathit{trailingZeros}(x)` those below the lowest 1. Both are $`w` for 0.
$`\mathit{ones}(x)` counts the ones of $`u`. $`\mathit{bitWidth}(x)` is the
number of bits that $`x` needs, or that $`-x - 1` needs when $`x < 0`. It leaves
out the sign, and is 0 for 0.
:::

:::readable MojoGrimoire.Core.ScalarInt.log2Ceil MojoGrimoire.Core.ScalarInt.log2Floor
*Definition: logarithms.* For $`x > 1`, $`\mathit{log2Ceil}(x)` is the least
$`n` with $`2^n \ge x`, and it is 0 for any other $`x`. For $`x > 0`,
$`\mathit{log2Floor}(x)` is the greatest $`n` with $`2^n \le x`, and it is
$`-1` for any other $`x`.
:::

:::readable MojoGrimoire.Core.ScalarInt.rotate
*Definition: turns.* $`\mathit{rotate}(x, k)` moves each bit of $`x` by $`k`
places to the left, and a bit that leaves there comes in at the right. A
negative $`k` turns the other way. Only $`k` modulo the width counts.
:::

:::readable MojoGrimoire.Core.reversedDigits MojoGrimoire.Core.bitFunctionTable
*Table: the functions of `std.bit`.* `count_leading_zeros`,
`count_trailing_zeros`, `pop_count`, `bit_width`, `log2_floor` and `log2_ceil`
give the numbers above. `bit_reverse` and `byte_swap` write the bits, or the
bytes, in the other order, and `bit_not` gives $`-x - 1`. `prev_power_of_two`
gives the greatest power of two that is not above $`x`, or 0 when $`x \le 0`.
Each result becomes a number of the type of $`x`, and wraps when that type does
not hold it, as the $`-1` of `log2_floor` does in an unsigned type.
:::

```pins

MojoGrimoire.Core.ScalarInt.pattern 6114987941897423212

MojoGrimoire.Core.bitLength 15506859758937134301

MojoGrimoire.Core.ScalarInt.leadingZeros 5813687167789942394

MojoGrimoire.Core.ScalarInt.trailingZeros 7750688984700774219

MojoGrimoire.Core.ScalarInt.ones 2647541966331969669

MojoGrimoire.Core.ScalarInt.bitWidth 14710763895264413661

MojoGrimoire.Core.ScalarInt.log2Ceil 3036213386294630793

MojoGrimoire.Core.ScalarInt.log2Floor 15576520545521766993

MojoGrimoire.Core.ScalarInt.rotate 10382226247285346920

MojoGrimoire.Core.reversedDigits 12078561634142966328

MojoGrimoire.Core.bitFunctionTable 2697436714192706834
```
