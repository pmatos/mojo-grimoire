import VersoManual
import MojoGrimoire.Parse.ViewParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The stored parts of a view" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.elementsView MojoGrimoire.Parse.TyEnv.viewPart? MojoGrimoire.Parse.TyEnv.viewReference? MojoGrimoire.Parse.viewPartChange?
*Rule: parts of a view.* For a view $`s` of elements, `s._len` is `len(s)` and `s._data` is
`s.unsafe_ptr()`. `s.as_ref()` is `Pointer(to=s[0])` without the check of the index. All three borrow what the view
borrows, and a pointer from a view that only reads does not write.

```
var l: List[Int] = [10, 11, 12]
var s = Span(l)[1:]
s.as_ref()[] = 7
print(l, s._len, s._data[1])  # [10, 7, 12] 2 12
```

An assignment to one of the two parts makes $`s` another view: `s._len = 1` leaves only the first element, and
`s._data = p` moves the view to the target of $`p`. A view of a text has no such parts.
:::

```pins
MojoGrimoire.Parse.elementsView 3994046888245117838
MojoGrimoire.Parse.TyEnv.viewPart? 7437013051250555427
MojoGrimoire.Parse.TyEnv.viewReference? 8817933028976997727
MojoGrimoire.Parse.viewPartChange? 6844876451543496119
```
