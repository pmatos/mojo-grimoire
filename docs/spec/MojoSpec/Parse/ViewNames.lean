import VersoManual
import MojoGrimoire.Parse.ViewNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The values that views show" =>

:::moduleDocs
:::

A view shows the elements of a list or an array. When no variable of the
program holds that list, as in `f(mk())` or `f([1, 2])` where `f` takes a
view, a hidden variable does, and it lives as long as the view.

:::readable MojoGrimoire.Parse.viewName MojoGrimoire.Parse.Place.numberViews MojoGrimoire.Parse.Expr.numberViews MojoGrimoire.Parse.Expr.listNumberViews MojoGrimoire.Parse.Stmt.numberViews MojoGrimoire.Parse.Stmt.listNumberViews MojoGrimoire.Parse.numberedViews
*Definition: one hidden variable for each value.* The hidden variables of a
function are numbered in the order of its text, the blocks that a statement
holds included. Two views in one function, such as those of
`f([1]) + f([2])`, so show two values, and each value is destroyed after the
last use of its own view.
:::

```pins
MojoGrimoire.Parse.viewName 3960425893991274266

MojoGrimoire.Parse.Place.numberViews 18074263989956990757

MojoGrimoire.Parse.Expr.numberViews 9491423485684924625

MojoGrimoire.Parse.Expr.listNumberViews 14275267360432406781

MojoGrimoire.Parse.Stmt.numberViews 7200230235241367627

MojoGrimoire.Parse.Stmt.listNumberViews 3436930752160425803

MojoGrimoire.Parse.numberedViews 4642346638762803858
```
