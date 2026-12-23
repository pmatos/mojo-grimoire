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
the one that a variable declared `var N = e` in the same place has.
:::

:::readable MojoGrimoire.Comptime.evalFuel MojoGrimoire.Comptime.evaluate
*Rule: evaluation.* The value of `e` at compile time is the value that a
function `def value() -> T: return e` of the program returns, by the rules of
the chapter on execution. What it prints is lost. A run that raises, that
indexes out of bounds or that fails in any other way makes the program
invalid.
:::

:::readable MojoGrimoire.Comptime.elementValues MojoGrimoire.Comptime.reifyAll MojoGrimoire.Comptime.reify MojoGrimoire.Comptime.typed
*Definition: a value as an expression.* A computed value stands in the
program as an expression that gives it: a literal for a number, a `Bool` or a
string, and a literal of its type for a list, an array, a tuple or an optional
value. A value of a struct stands as its fields. No initializer and no copy
runs to make it, but its destructor runs when it dies.
:::

```pins

MojoGrimoire.Comptime.valueName 11774304499842307547

MojoGrimoire.Comptime.Stmt.valueDecl 7779429790424908397

MojoGrimoire.Comptime.Stmt.blockValueDecl 2415064708195538679

MojoGrimoire.Comptime.bodiless 7861007157083474190

MojoGrimoire.Comptime.typeWhere 18114152834020509797

MojoGrimoire.Comptime.writtenTy 6324533309580019959

MojoGrimoire.Comptime.evalFuel 2122546974996498731

MojoGrimoire.Comptime.evaluate 11088685887934330733

MojoGrimoire.Comptime.elementValues 3190144216968652546

MojoGrimoire.Comptime.reifyAll 3575825594857198175

MojoGrimoire.Comptime.reify 9340391038713645541

MojoGrimoire.Comptime.typed 7089032965488745497
```
