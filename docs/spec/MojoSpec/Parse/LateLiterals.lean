import VersoManual
import MojoGrimoire.Parse.LateLiterals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Literals that a later argument changes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.placeVars MojoGrimoire.Parse.exprVars MojoGrimoire.Parse.listVars
*Definition: the variables of an expression.* These are all the variables
that its text names, those in the indices of its places included.
:::

:::readable MojoGrimoire.Parse.lateVars MojoGrimoire.Parse.lateListVars
*Definition: what a literal reads when it is made.* An element that is a
place, a subscript or a call that returns a reference is read when the list
is made. So are the elements of a literal inside the literal. An operator,
a written copy `x.copy()` and any other call give their value earlier, when
the element is evaluated: in `[x, x + 1]` only the first element reads `x`
late.
:::

:::readable MojoGrimoire.Parse.changing MojoGrimoire.Parse.placeChanges MojoGrimoire.Parse.exprChanges MojoGrimoire.Parse.argChanges
*Definition: what an argument may change.* A call may change a variable that
it is given for a `mut` or `ref` parameter, or as the receiver of a method
whose `self` is one of these. A transfer moves its variable. Calls and
transfers at any depth of the argument count.
:::

:::readable MojoGrimoire.Parse.outsideLateLiteral MojoGrimoire.Parse.TyEnv.lateLiteral
*Outside the subset.* A literal passed as a view is outside the subset when
it reads a variable late that a later argument may change. An earlier
argument does no harm: it is evaluated before the list is made in any case.
:::

```pins

MojoGrimoire.Parse.placeVars 8602340266142431926

MojoGrimoire.Parse.exprVars 9877196425160067243

MojoGrimoire.Parse.listVars 6010837703125531062

MojoGrimoire.Parse.lateVars 8477831224970605400

MojoGrimoire.Parse.lateListVars 15947965594026902050

MojoGrimoire.Parse.changing 2821870216908395954

MojoGrimoire.Parse.placeChanges 52073701370422620

MojoGrimoire.Parse.exprChanges 14504301644422050047

MojoGrimoire.Parse.argChanges 13914580865179541030

MojoGrimoire.Parse.outsideLateLiteral 15782982675714140366

MojoGrimoire.Parse.TyEnv.lateLiteral 16217851530731760308
```
