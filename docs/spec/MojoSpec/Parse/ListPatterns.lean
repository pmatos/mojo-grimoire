import VersoManual
import MojoGrimoire.Parse.ListPatterns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The parts of a list pattern" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sequenceElement?
*Definition: sequences.* A list pattern `[p, q]` matches values of a list, an
array, a view, or a struct that declares `__len__` and `__getitem__`.
:::

:::readable MojoGrimoire.Parse.lengthOf MojoGrimoire.Parse.patternElement MojoGrimoire.Parse.fixedPlace
*Rule: the elements of a list pattern.* The length is asked for first. A list
pattern without `*` matches a sequence of as many elements as it has patterns,
and one with `*` a sequence of at least as many as it has other patterns. The
patterns before the `*` match the elements from the start, and those after it
match the last ones.
:::

:::readable MojoGrimoire.Parse.restPart MojoGrimoire.Core.Rest.value
*Rule: the rest of a list.* The name after the `*` stands for the slice of the
elements between the others. For a list it is a view of them, `xs[i:j]`, and
for a struct what its `__getitem__` makes of the slice. The slice is taken
also when the name is not used, but not for `*_`.
:::

```pins

MojoGrimoire.Parse.sequenceElement? 18339915632180900539

MojoGrimoire.Parse.lengthOf 10766723507185157523

MojoGrimoire.Parse.patternElement 13498759804222703837

MojoGrimoire.Parse.restPart 9429260492452595042

MojoGrimoire.Core.Rest.value 10803483544321968281

MojoGrimoire.Parse.fixedPlace 3364056184553493258
```
