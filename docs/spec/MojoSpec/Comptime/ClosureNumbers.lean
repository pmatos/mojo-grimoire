import VersoManual
import MojoGrimoire.Comptime.ClosureNumbers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbers of functions inside others: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.nextHeadNumber MojoGrimoire.Comptime.Place.numberClosures MojoGrimoire.Comptime.Expr.numberClosures MojoGrimoire.Comptime.Expr.listNumberClosures MojoGrimoire.Comptime.Stmt.numberClosures MojoGrimoire.Comptime.Stmt.listNumberClosures MojoGrimoire.Comptime.withClosureNumbers
*Definition: one closure in all instances.* Each `def` in a block and each `lambda` of the program is
one, in all the instances of the declaration that it stands in, and no other one, whatever its name and its body are.
:::

```pins
MojoGrimoire.Comptime.nextHeadNumber 2897278118764365008

MojoGrimoire.Comptime.Place.numberClosures 17370660625762199589

MojoGrimoire.Comptime.Expr.numberClosures 9520799695060649078

MojoGrimoire.Comptime.Expr.listNumberClosures 17441347084623724220

MojoGrimoire.Comptime.Stmt.numberClosures 14052237908399103025

MojoGrimoire.Comptime.Stmt.listNumberClosures 13503219020529701124

MojoGrimoire.Comptime.withClosureNumbers 8330920949454632610
```
