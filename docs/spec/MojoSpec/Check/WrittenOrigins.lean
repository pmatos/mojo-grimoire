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

:::readable MojoGrimoire.Check.indexError
*Rule: the index in an origin.* The origin of `xs[i]` is that of every element of `xs`, whichever number `i` is. The
index must still have a value of a number type: a name that nothing in scope has is `unknownVariable`, and an
index of another type is `noMatchingMethod`.
:::

```pins

MojoGrimoire.Check.namesNoPlace 15903649225318924030

MojoGrimoire.Check.noOriginError 11399725429777234026

MojoGrimoire.Check.indexError 17876637759264329416
```
