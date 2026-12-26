import VersoManual
import MojoGrimoire.Check.RefusedLiterals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List literals given to a view taken by reference" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.literalHolds MojoGrimoire.Check.refusesLiteral
*Rule: a list literal for a `ref` view.* A parameter `ref s: Span[T, _]` takes no list
literal. One whose elements convert to $`T` is `noMatchingInit`, as no initializer
makes the view: `[1, 2.5]` for a `Span[Int, _]`, and `[a]` for a `Span[List[Int], _]`, where `a` is
a list. As that is found when the view is made, it comes after the misfits of
every other argument. Any other literal is `typeMismatch`, such as an empty one, `[x]` for a
`Span[Int, _]`, where `x` is a `Float64`, and every literal for a `Span[mut=True, T, _]`.
:::

```pins
MojoGrimoire.Check.literalHolds 13920822636938113251

MojoGrimoire.Check.refusesLiteral 5459986199481319
```
