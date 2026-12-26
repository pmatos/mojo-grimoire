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

:::readable MojoGrimoire.Parse.ViewArm MojoGrimoire.Parse.TyEnv.viewArm? MojoGrimoire.Parse.TyEnv.shownElem? MojoGrimoire.Parse.needsNone
*Definition: an arm that is a view.* An arm shows a part of a place when it is a
contiguous slice of a place that names storage, with bounds of the type `Int`, when it is
`Span(xs)` of one, or when it is a variable of a view, which shows all of itself. The place is a list, an
array or a view, and no view of a text. `a.as_imm()` shows what $`a` shows, and
only reads it. An arm may also be a conditional with two such arms:

```
var v = xs[1:] if c else (ys[:2] if d else zs[:])
```

Neither a bound nor a condition may need a statement of its own.
:::

:::readable MojoGrimoire.Parse.ViewArm.bases MojoGrimoire.Parse.ViewArm.starts MojoGrimoire.Parse.ViewArm.stops MojoGrimoire.Parse.ViewArm.anyReads
*Definition: the parts of an arm.* An arm that is a conditional shows a part of one of several places.
When one of its parts only reads, all of it only reads, and so does the conditional that it is an arm of.
:::

:::readable MojoGrimoire.Parse.TyEnv.viewArms? MojoGrimoire.Parse.TyEnv.pairedArms?
*Rule: two arms that are views.* `a if c else b` is a view when both arms show
elements of one type. A list may stand as an arm by its name only beside
a view of that same list, as in `xs if c else xs[1:]`, and then shows all of its
elements. This holds inside an arm too: `xs[1:] if c else (ys[1:] if d else ys)` is a view. Two variables of one view type are a reference to one of them, as two
variables of any other type are.
:::

:::readable MojoGrimoire.Parse.TyEnv.eitherView? MojoGrimoire.Parse.TyEnv.listArms?
*Rule: two arms that show different things.* When no part of one place stands for both arms, `a if c else b` is a view whose type
names what either arm shows, as in `a.strip() if c else b.strip()`. A change of `a` or of `b` ends it, whichever arm the condition
chose. The arms may be conditionals themselves. Two lists of views have a type in common only when their views name the same
origin.
:::

:::readable MojoGrimoire.Parse.TyEnv.knownViews
*Definition: the conditionals of views in the subset.* It is known what a
conditional with a view as an arm gives when it is a reference to one of two
variables, when it is a view by the rules above, and when it has no type: the
elements of the arms differ in type, or a view of one place stands beside
another list, `xs[1:] if c else ys`, which is `typeMismatch`. A variable of a
view beside a list is outside the subset, because the view may show that list.
:::

:::readable MojoGrimoire.Parse.TyEnv.valueless
*Rule: a loop over arms of two types.* A `for` over such a conditional that has no type is
`typeMismatch`, as the conditional is anywhere else.
:::

```pins

MojoGrimoire.Parse.ViewArm 13861616935871327149

MojoGrimoire.Parse.TyEnv.viewArm? 345092338767993561

MojoGrimoire.Parse.TyEnv.shownElem? 11530828443478798525

MojoGrimoire.Parse.TyEnv.viewArms? 3219429100972263113

MojoGrimoire.Parse.TyEnv.knownViews 13373305746377857702

MojoGrimoire.Parse.TyEnv.valueless 8601290617023193379

MojoGrimoire.Parse.needsNone 11311472413962340504

MojoGrimoire.Parse.ViewArm.bases 12584716449331247803

MojoGrimoire.Parse.ViewArm.starts 1838799859980192163

MojoGrimoire.Parse.ViewArm.stops 16086948835219161128

MojoGrimoire.Parse.ViewArm.anyReads 6448298859108799593

MojoGrimoire.Parse.TyEnv.pairedArms? 10338105284375188999

MojoGrimoire.Parse.TyEnv.eitherView? 7643999279107897281

MojoGrimoire.Parse.TyEnv.listArms? 11246253940404457536
```
