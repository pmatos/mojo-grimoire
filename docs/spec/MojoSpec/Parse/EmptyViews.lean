import VersoManual
import MojoGrimoire.Parse.EmptyViews
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Views of no elements" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.emptyView? MojoGrimoire.Parse.emptyCall?
*Rule: a view of nothing.* `Span[T, o]()` is a view with no elements, for an origin $`o` that the
type names: a place, an origin parameter, or the origin of memory that never changes, that no
variable holds or that any may hold. `{}` is the same view where such a type is
expected. `Span[T]()` and `Span[T, _]()` are `noMatchingInit`, since nothing tells the origin.

```
var a = Span[Int, ImmStaticOrigin]()
var b: Span[Int, ImmStaticOrigin] = {}
print(len(a), a == b)  # 0 True
```

The view borrows the place in its origin like any other view of it.
:::

:::readable MojoGrimoire.Parse.viewFrom?
*Definition: a view from a pointer.* `Span[T, o](unsafe_ptr=p, length=n)` makes a view of $`n` values from the
pointer $`p`, and `Span[T, o]()` one of none.
:::

```pins
MojoGrimoire.Parse.viewFrom? 4809210391564427109

MojoGrimoire.Parse.emptyView? 13998274943297394432
MojoGrimoire.Parse.emptyCall? 13922684999771233706
```
