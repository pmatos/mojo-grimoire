import VersoManual
import MojoGrimoire.Core.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Integer ranges" =>

:::moduleDocs
:::

An integer progression describes the mathematical positions of a
range loop, the elements collected in `List[Int](r)` from a range
`r`, and the positions taken by a strided slice. See *Range values*
for the conversion between a stored range and its progression.

:::readable MojoGrimoire.Core.IntRange MojoGrimoire.Core.IntRange.ofArgs
*Definition: the bounds of a range.* A range has a start $`a`, an end
$`b` and a step $`s`. The call `range(b)` starts at zero and takes steps
of one. The call `range(a, b)` gives the start as well. The call
`range(a, b, s)` also gives the step. No other number of arguments fits.
:::

:::readable MojoGrimoire.Core.IntRange.length
*Definition: the size of a progression.* A positive step counts up to but
excludes the end. A negative step counts down to but excludes the end.
The progression is empty if the step is zero, the bounds are equal or the step
leads away from the end. Otherwise its size is the distance between the
bounds divided by the magnitude of the step, rounded up. This count can
exceed the largest $`\mathsf{Int}`.
:::

:::readable MojoGrimoire.Core.IntRange.get MojoGrimoire.Core.IntRange.get?
*Definition: an element of a progression.* At position $`k`, counting from zero,
the mathematical value is $`a + k s`. It lies between the bounds of
the progression. A position at or beyond its size has no element. Indexing
a range value directly has its own arithmetic rule.
:::

```pins
MojoGrimoire.Core.IntRange 14853974271219506241

MojoGrimoire.Core.IntRange.ofArgs 2819222507620237818

MojoGrimoire.Core.IntRange.length 674827993674443275

MojoGrimoire.Core.IntRange.get 6653265456252338281

MojoGrimoire.Core.IntRange.get? 5477920206716848552
```
