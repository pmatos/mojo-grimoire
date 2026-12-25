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

```pins
MojoGrimoire.Check.viewsTemporary 12762162955110264191

MojoGrimoire.Check.viewedAs 2700706477718683319
```
