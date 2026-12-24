import VersoManual
import MojoGrimoire.Comptime.Redeclared
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "One name for each constant of a block: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.declaredNames MojoGrimoire.Comptime.redeclared? MojoGrimoire.Comptime.twiceDeclared
*Definition: the names of a block.* The arguments of a function belong to its
body, and the variable of a loop to the body of the loop.
:::

:::readable MojoGrimoire.Comptime.onceDeclaredIn MojoGrimoire.Comptime.onceDeclared
*Rule: a name that is declared twice.* `comptime k = 1` and `var k = 2` in one
block, in either order, is the error `duplicate`. In a block inside, `k` is
another name.
:::

```pins

MojoGrimoire.Comptime.declaredNames 7945289877100215351

MojoGrimoire.Comptime.redeclared? 1910290185837755301

MojoGrimoire.Comptime.twiceDeclared 11148626255004934697

MojoGrimoire.Comptime.onceDeclaredIn 3830391867006940920

MojoGrimoire.Comptime.onceDeclared 13467684486056398611
```
