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

MojoGrimoire.Parse.placeVars 12659350530847394947

MojoGrimoire.Parse.exprVars 12272716017954748741

MojoGrimoire.Parse.listVars 9829855369870057133

MojoGrimoire.Parse.lateVars 17393484960995546184

MojoGrimoire.Parse.lateListVars 13082662988844779422

MojoGrimoire.Parse.changing 9341819905068050019

MojoGrimoire.Parse.placeChanges 7173043236738361090

MojoGrimoire.Parse.exprChanges 15649711679167896263

MojoGrimoire.Parse.argChanges 15944549861755212860

MojoGrimoire.Parse.outsideLateLiteral 10187245904757358207

MojoGrimoire.Parse.TyEnv.lateLiteral 6497428019748035977
```
