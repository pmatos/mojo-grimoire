import VersoManual
import MojoGrimoire.Parse.ListPatterns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The parts of a list pattern" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sequenceElement? MojoGrimoire.Parse.sequenceFault MojoGrimoire.Parse.hasSlices
*Definition: sequences.* A list pattern `[p, q]` matches values of a list, an
array, a view, a range, or a struct that is `Sized` and declares `__len__` and
`__getitem__`. A number is a vector of one lane, and so a sequence of itself:
`case [a]` matches an `Int` that a variable holds, but a literal as the subject is
no sequence. Any other value is an `invalidPattern`. A struct that is `Sized`
without a subscript is `notAList` in a `case`, and lacks the member `__getitem__`
in a statement (`unknownAttribute`), as a tuple does there.

Numbers and ranges have no slices, so a name after `*` is a `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.lengthOf MojoGrimoire.Parse.patternElement MojoGrimoire.Parse.fixedPlace
*Rule: the elements of a list pattern.* The length is asked for first. A list
pattern without `*` matches a sequence of as many elements as it has patterns,
and one with `*` a sequence of at least as many as it has other patterns. The
patterns before the `*` match the elements from the start, and those after it
match the last ones.
:::

:::readable MojoGrimoire.Parse.restPart MojoGrimoire.Parse.restStop MojoGrimoire.Parse.restValue MojoGrimoire.Core.Rest.value
*Rule: the rest of a list.* The name after the `*` stands for the slice of the
elements between the others. For a list it is a view of them, `xs[i:j]`, and
for a struct what its `__getitem__` makes of the slice. The slice is taken
also when the name is not used. In a `case`, `*_` takes none.
:::

```pins

MojoGrimoire.Parse.sequenceElement? 13892438204528114514

MojoGrimoire.Parse.lengthOf 9781763983107023134

MojoGrimoire.Parse.patternElement 312208678948798108

MojoGrimoire.Parse.restPart 3208061417107770212

MojoGrimoire.Core.Rest.value 16469050259409489975

MojoGrimoire.Parse.fixedPlace 3364056184553493258

MojoGrimoire.Parse.sequenceFault 2034313514793462829

MojoGrimoire.Parse.hasSlices 2940148729075071562

MojoGrimoire.Parse.restStop 14572017938897022885

MojoGrimoire.Parse.restValue 16468131649067592313
```
