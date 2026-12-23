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
MojoGrimoire.Parse.viewName 11446560505368656104

MojoGrimoire.Parse.Place.numberViews 10419374772486470556

MojoGrimoire.Parse.Expr.numberViews 6503335016324525273

MojoGrimoire.Parse.Expr.listNumberViews 958180923953838368

MojoGrimoire.Parse.Stmt.numberViews 12457971246894645997

MojoGrimoire.Parse.Stmt.listNumberViews 8781621429480754299

MojoGrimoire.Parse.numberedViews 11110151818964841947
```
