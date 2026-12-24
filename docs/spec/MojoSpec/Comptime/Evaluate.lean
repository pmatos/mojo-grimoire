import VersoManual
import MojoGrimoire.Comptime.Evaluate
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Computing a value: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.valueName MojoGrimoire.Comptime.Stmt.valueDecl MojoGrimoire.Comptime.Stmt.blockValueDecl MojoGrimoire.Comptime.bodiless MojoGrimoire.Comptime.typeWhere MojoGrimoire.Comptime.writtenTy
*Definition: the type of a constant.* The type of `e` in `comptime N = e` is
the one that a variable declared `var N = e` in the same place has. It
depends on the signatures of the other declarations, not on their bodies.
:::

:::readable MojoGrimoire.Comptime.evalFuel MojoGrimoire.Comptime.evaluate
*Rule: evaluation.* The value of `e` at compile time is the value that a
function `def value() -> T: return e` of the program returns, by the rules of
the chapter on execution. What it prints is lost. A run that raises, that
indexes out of bounds, that crashes (`crashReport`) or that fails in any other way is
`failedEvaluation`.
:::

:::readable MojoGrimoire.Comptime.elementValues MojoGrimoire.Comptime.reifyAll MojoGrimoire.Comptime.reify MojoGrimoire.Comptime.typed
*Definition: a value as an expression.* A computed value stands in the
program as an expression that gives it: a literal for a number, a `Bool` or a
string, and a literal of its type for a list, an array, a tuple or an optional
value. A value of a struct stands as its fields. No initializer and no copy
runs to make it, but its destructor runs when it dies.
:::

```pins
MojoGrimoire.Comptime.valueName 13692197117796397034

MojoGrimoire.Comptime.Stmt.valueDecl 13211960499292483307

MojoGrimoire.Comptime.Stmt.blockValueDecl 6034563001818044966

MojoGrimoire.Comptime.bodiless 12511601043495227629

MojoGrimoire.Comptime.typeWhere 12802493159944322561

MojoGrimoire.Comptime.writtenTy 2479177453717096174

MojoGrimoire.Comptime.evalFuel 9052106973408985181

MojoGrimoire.Comptime.evaluate 11877456296754284836

MojoGrimoire.Comptime.elementValues 3808267197474360565

MojoGrimoire.Comptime.reifyAll 9802743069756503353

MojoGrimoire.Comptime.reify 5219172672963776885

MojoGrimoire.Comptime.typed 8584177659825172468
```
