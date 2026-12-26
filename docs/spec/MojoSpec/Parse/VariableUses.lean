import VersoManual
import MojoGrimoire.Parse.VariableUses
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which variables a statement uses: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Place.names MojoGrimoire.Parse.Expr.names MojoGrimoire.Parse.Expr.listNames MojoGrimoire.Parse.Stmt.names MojoGrimoire.Parse.Stmt.blockNames
*Definition: naming a variable.* A statement names a variable when the
variable occurs anywhere in it, as the root of a place, as what is called or
as what is declared.
:::

:::readable MojoGrimoire.Parse.Stmt.reads MojoGrimoire.Parse.Expr.reads MojoGrimoire.Parse.Expr.listReads MojoGrimoire.Parse.Place.reads
*Definition: a statement that reads a name itself.* A statement reads the
variables that it names wherever its own expressions are evaluated each time
that it runs: the iterable of a `for` and the condition of an `if` are among
these. The blocks that it holds, the condition of a `while`, the arms of a
conditional expression and the right operand of `and` or `or` are not. A
conditional that chooses between two places reads both.
:::

```pins
MojoGrimoire.Parse.Place.names 10250675709531339377

MojoGrimoire.Parse.Expr.names 5886309188891625921

MojoGrimoire.Parse.Expr.listNames 14887453692448243964

MojoGrimoire.Parse.Stmt.names 8221717148056970821

MojoGrimoire.Parse.Stmt.blockNames 2664953716897968439

MojoGrimoire.Parse.Stmt.reads 6865109894917455943

MojoGrimoire.Parse.Expr.reads 2120722761696591049

MojoGrimoire.Parse.Expr.listReads 18377551224028277682

MojoGrimoire.Parse.Place.reads 18206409676629069548
```
