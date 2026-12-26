import VersoManual
import MojoGrimoire.Parse.ViewSyntax
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of views: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.viewName? MojoGrimoire.Parse.viewMut MojoGrimoire.Parse.viewOrigin
*Definition: the parts of the type of a view.* The type of a view names the
type of its elements and, after it, its origin. `_` leaves the origin to be
found, and `mut=True` or `mut=False` before the element type says whether the
view can change its elements. An origin written with `origin_of` is a part of the type, as in that of a pointer:
`Span[Int, origin_of(a)]` is the type of a view of the array `a`, and `Span[Int, origin_of(xs[0])]` that of a view
of the list `xs`. No view has the type `Span[Int, origin_of(xs)]`. `MutSpan` and `ImmSpan` are views that say `mut=True` and
`mut=False`.
:::

:::readable MojoGrimoire.Parse.textView MojoGrimoire.Parse.bareTextView MojoGrimoire.Parse.heldType
*Definition: the type of a view of a text.* `StringSpan[o]` is a view of a text whose
origin is `o`: `origin_of(p)` for a place, or `v.origin` for another view. `StringSpan`
with no origin takes that of the value, so it is the type of a parameter or of a
variable with a first value. As the type of an element, as in `List[StringSpan]`, or of a
variable with no value, it is incomplete and is rejected. The older name `StringSlice`
means the same, and `StringSpan[StaticConstantOrigin]` is `StaticString`.
`StringSpan[origin_of(p)]` names the origin of the view, as `Pointer[T, origin_of(p)]` does. In the arguments of
`Tuple` and `Optional` any `Span[T, o]` and `StringSpan[o]` does.
:::

```pins
MojoGrimoire.Parse.heldType 16161767461194987439

MojoGrimoire.Parse.bareTextView 16998758143144136241

MojoGrimoire.Parse.viewName? 4082834582365626378

MojoGrimoire.Parse.viewMut 11197351983360356590

MojoGrimoire.Parse.viewOrigin 11725377489370788482

MojoGrimoire.Parse.textView 14471462057030448356
```
