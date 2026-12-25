import VersoManual
import MojoGrimoire.Parse.ViewConditional
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conditional expressions of views" =>

:::moduleDocs
:::

A view is a value that refers to the elements of a list. When a condition
chooses between two views, the origin of the result names the places of both.

:::readable MojoGrimoire.Parse.ViewArm MojoGrimoire.Parse.TyEnv.viewArm? MojoGrimoire.Parse.TyEnv.shownElem?
*Definition: an arm that is a view.* An arm shows a part of a place when it is a
contiguous slice of a place that names storage, with bounds of the type `Int`, or
a variable of a view, which shows all of itself. The place is a list, an
array or a view, and no view of a text.
:::

:::readable MojoGrimoire.Parse.TyEnv.viewArms?
*Rule: two arms that are views.* `a if c else b` is a view when both arms show
elements of one type. A list may stand as an arm by its name only beside
a view of that same list, as in `xs if c else xs[1:]`, and then shows all of its
elements. Two variables of one view type are a reference to one of them, as two
variables of any other type are.
:::

:::readable MojoGrimoire.Parse.TyEnv.knownViews
*Definition: the conditionals of views in the subset.* It is known what a
conditional with a view as an arm gives when it is a reference to one of two
variables, when it is a view by the rule above, and when it has no type: the
elements of the arms differ in type, or a view of one place stands beside
another list, `xs[1:] if c else ys`, which is `typeMismatch`. A variable of a
view beside a list is outside the subset, because the view may show that list.
:::

:::readable MojoGrimoire.Parse.TyEnv.valueless
*Rule: a loop over arms of two types.* A `for` over such a conditional that has no type is
`typeMismatch`, as the conditional is anywhere else.
:::

```pins

MojoGrimoire.Parse.ViewArm 11954191084704823093

MojoGrimoire.Parse.TyEnv.viewArm? 13308805593722746091

MojoGrimoire.Parse.TyEnv.shownElem? 11530828443478798525

MojoGrimoire.Parse.TyEnv.viewArms? 18402998673589969602

MojoGrimoire.Parse.TyEnv.knownViews 6924598044440135004

MojoGrimoire.Parse.TyEnv.valueless 8601290617023193379
```
