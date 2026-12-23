import VersoManual
import MojoGrimoire.Check.SliceMisfit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parts that no slice takes" =>

:::moduleDocs
:::

The start and the end of a slice are each an optional $`\mathsf{Int}`,
which no list literal initializes. The step is an $`\mathsf{Int}`, which no
optional value initializes.

:::readable MojoGrimoire.Check.sliceMisfit
*Definition: the error of a part that does not fit.* A part fits when its
type is $`\mathsf{Int}`, an optional $`\mathsf{Int}` or `None`, or is not
known from the form of the expression. A list literal as the start or the
end counts so when its elements are $`\mathsf{Int}`s and there is at least
one. When every part fits so, and one is a list literal or an optional step,
the error is that no initializer fits an $`\mathsf{Int}`. When another part
does not fit beside it, or the start or the end is a number of another type,
the error is that no method `__getitem__` fits. An array has a single
`__getitem__` that takes a slice. So a part of one that does not fit always
gives the error of the initializer. For a String, the ambiguity of an
otherwise matching contiguous slice comes before that error. A strided slice
fits no String getter.
:::

```pins
MojoGrimoire.Check.sliceMisfit 5323569698274084071
```
