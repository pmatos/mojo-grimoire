import VersoManual
import MojoGrimoire.Check.SliceMisfit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List literals as the bounds of a slice" =>

:::moduleDocs
:::

The start and the end of a slice are each an optional $`\mathsf{Int}`,
which no list literal initializes. So a slice with a list literal as its
start or its end is not valid.

:::readable MojoGrimoire.Check.sliceMisfit
*Definition: the error of a list literal as a bound.* When the literal's
elements are $`\mathsf{Int}`s, there is at least one, and the other parts
of the slice fit, the error is that no initializer fits an
$`\mathsf{Int}`. In every other case with a list literal as the start or
the end, the error is that no method `__getitem__` fits. A part fits when
its type is $`\mathsf{Int}` or `None`, or is not known from the form of
the expression. For a String, the ambiguity of an otherwise matching
contiguous slice comes before this initializer failure. A strided
slice fits no String getter.
:::

:::readable MojoGrimoire.Check.sliceMisfit_plain
*Fact: parts that are no list literals.* A slice none of whose arguments
is a list literal has no error of this kind.
:::

```pins
MojoGrimoire.Check.sliceMisfit 12968181433114937604

MojoGrimoire.Check.sliceMisfit_plain 3058520203863923240
```
