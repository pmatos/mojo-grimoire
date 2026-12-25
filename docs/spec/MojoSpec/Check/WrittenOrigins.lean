import VersoManual
import MojoGrimoire.Check.WrittenOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What is no origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.namesNoPlace MojoGrimoire.Check.noOriginError
*Rule: what is no origin.* A type, a literal or a function has no origin. Written where an origin is expected, as in
`Pointer[Int, Int]` or `V[3](p)`, it is `typeMismatch`. As an argument of `origin_of`, which takes places, it is
`escapingReference`: `origin_of(3)`. A name that nothing in scope has is `unknownVariable` in both.
:::

:::readable MojoGrimoire.Check.indexError MojoGrimoire.Check.indexPathType MojoGrimoire.Check.countedElem
*Rule: the index in an origin.* The origin of `xs[i + 1]` is that of every element of `xs`, whichever number the index
gives. The index never runs, but its names and its types count:

- A variable, a field, an element and the result of a function of the program must each be a number. If one is of
  another type, or is a literal text or the name of a type, the error is `noMatchingMethod`.
- An argument of a call may have any type, as in `origin_of(xs[len(ys)])`.
- A name that nothing in scope has is `unknownVariable`, also in an argument, and a missing field is `unknownAttribute`.
:::

```pins

MojoGrimoire.Check.namesNoPlace 15903649225318924030

MojoGrimoire.Check.noOriginError 11399725429777234026

MojoGrimoire.Check.indexError 7611061682219535965

MojoGrimoire.Check.indexPathType 2739031823021734439

MojoGrimoire.Check.countedElem 11235468636208158383
```
