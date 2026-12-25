import VersoManual
import MojoGrimoire.Check.ViewParams
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a parameter that takes a view accepts" =>

:::moduleDocs
:::

A `read` parameter `s: Span[T, _]` takes a view, and what converts to one. A `ref`
or `mut` parameter takes a view alone.

:::readable MojoGrimoire.Check.viewsTemporary MojoGrimoire.Check.viewedAs
*Rule: a view of a temporary.* A view of a value that no place holds only reads its
elements. So `g([1, 2][:])` is `typeMismatch` where `g` takes a
`Span[mut=True, Int, _]`, `read` or `ref`. Passed `mut`, the view is
`immutablePlace` first, as any value is.
:::

:::readable MojoGrimoire.Check.literalHolds MojoGrimoire.Check.refusesLiteral
*Rule: a list literal for a `ref` view.* A literal whose elements fit those of
the view is `noMatchingInit`: no initializer of a view makes one from it. As that
is found when the view is made, it comes after the misfits of every
other argument. A literal that does not fit, an empty one, and any literal for a
`Span[mut=True, T, _]` are `typeMismatch`.
:::

```pins
MojoGrimoire.Check.viewsTemporary 12762162955110264191

MojoGrimoire.Check.viewedAs 2700706477718683319

MojoGrimoire.Check.literalHolds 5283611420956919796

MojoGrimoire.Check.refusesLiteral 7589134561070854178
```
