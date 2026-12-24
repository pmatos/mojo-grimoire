import VersoManual
import MojoGrimoire.Parse.ViewSyntax
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of views: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.viewName? MojoGrimoire.Parse.viewMut MojoGrimoire.Parse.originPath MojoGrimoire.Parse.originPlaces MojoGrimoire.Parse.viewOrigin
*Definition: the parts of the type of a view.* The type of a view names the
type of its elements and, after it, its origin. `_` leaves the origin to be
found, and `mut=True` or `mut=False` before the element type says whether the
view can change its elements. A place in `origin_of` is an element, as in
`origin_of(xs[0])`. `MutSpan` and `ImmSpan` are views that say `mut=True` and
`mut=False`.
:::

:::readable MojoGrimoire.Parse.textView MojoGrimoire.Parse.bareTextView
*Definition: the type of a view of a text.* `StringSpan[o]` is a view of a text whose
origin is `o`: `origin_of(p)` for a place, or `v.origin` for another view. `StringSpan`
with no origin takes that of the value, so it is the type of a parameter or of a
variable with a first value. As the type of an element, as in `List[StringSpan]`, or of a
variable with no value, it is incomplete and is rejected. The older name `StringSlice`
means the same, and `StringSpan[StaticConstantOrigin]` is `StaticString`.
In the arguments of `Tuple` and `Optional`, `Span[T, o]` and `StringSpan[o]` name the origin of the view, as
`Pointer[T, o]` does.
:::

```pins
MojoGrimoire.Parse.bareTextView 16998758143144136241

MojoGrimoire.Parse.viewName? 4082834582365626378

MojoGrimoire.Parse.viewMut 11197351983360356590

MojoGrimoire.Parse.originPath 1596669553026274611

MojoGrimoire.Parse.originPlaces 7353930415862627946

MojoGrimoire.Parse.viewOrigin 16443094036557579664

MojoGrimoire.Parse.textView 3903496020390283278
```
