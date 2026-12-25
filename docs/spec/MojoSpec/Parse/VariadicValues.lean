import VersoManual
import MojoGrimoire.Parse.VariadicValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function values that take any number of arguments: readable blocks" =>

:::moduleDocs
:::

What a value of a type such as `def(*Int) thin -> Int` is, and which other types it converts to.

:::readable MojoGrimoire.Parse.FnParams.unnamedPacks MojoGrimoire.Parse.packType
*Rule: the same type and conversion.* The name of `*xs` is no part of such a type, nor is that of `**k` when
there is no `*xs`. The type converts to one that differs only in the names of parameters that
also take an argument by position, or that has fewer default values. No other function type converts to it:

```
def count(first: Int, *rest: Int) -> Int: ...

var f: def(x: Int, *xs: Int) thin -> Int = count
var g: def(*Int) raises thin -> None = count  # error
```
:::

:::readable MojoGrimoire.Parse.calledStruct
*Definition: the struct of a type.* A type of functions that take any number of arguments stands
for a struct. A value of it says which function of the program it is, and its `__call__` has the
parameters, the default values and the result of the type and calls that function with all that it is given. So
a call of the value binds, converts, copies and destroys its arguments as a call of a method does.
:::

:::readable MojoGrimoire.Parse.namePart MojoGrimoire.Parse.calledName? MojoGrimoire.Parse.standsForStruct MojoGrimoire.Parse.Ty.called MojoGrimoire.Parse.FnParams.called MojoGrimoire.Parse.Ty.calledTypes MojoGrimoire.Parse.FnParams.calledTypes
*Notation: the struct in the place of the type.* The struct has a name that no program writes, which
tells the type. It stands wherever the program writes the type, also inside another one.
:::

:::readable MojoGrimoire.Parse.Stmt.writtenTypes MojoGrimoire.Parse.Stmt.blockWrittenTypes MojoGrimoire.Parse.programBodies MojoGrimoire.Parse.programTypes MojoGrimoire.Parse.calledValues MojoGrimoire.Parse.calledFunctions MojoGrimoire.Parse.calledTypes
*Notation: the types and the values of a program.* The types are those that signatures, fields and
declarations of variables write, and those of the functions that some expression names as
a value. An overloaded or generic function is no such value here.
:::

:::readable MojoGrimoire.Parse.withCalledValues MojoGrimoire.Parse.withFunctionTypes
*Definition: the program with these structs.* A function used as a value gets a second function
that makes the value, and the name, where nothing calls it, is a call of that one.
:::

```pins
MojoGrimoire.Parse.FnParams.unnamedPacks 16748223907142117384

MojoGrimoire.Parse.packType 7531377295162069463

MojoGrimoire.Parse.calledStruct 3437814019554151279

MojoGrimoire.Parse.namePart 13102163092107374576

MojoGrimoire.Parse.calledName? 12218219579448357382

MojoGrimoire.Parse.standsForStruct 5995016443272677846

MojoGrimoire.Parse.Ty.called 5091839264035511392

MojoGrimoire.Parse.FnParams.called 18343930354513972350

MojoGrimoire.Parse.Ty.calledTypes 17332760000884049277

MojoGrimoire.Parse.FnParams.calledTypes 745919612297815509

MojoGrimoire.Parse.Stmt.writtenTypes 1430286591822736563

MojoGrimoire.Parse.Stmt.blockWrittenTypes 12227761434241911041

MojoGrimoire.Parse.programBodies 13989646426065393865

MojoGrimoire.Parse.programTypes 275326631887361994

MojoGrimoire.Parse.calledValues 10495414040700598611

MojoGrimoire.Parse.calledFunctions 9971428889989365994

MojoGrimoire.Parse.calledTypes 6018584469101973698

MojoGrimoire.Parse.withCalledValues 6813461692728176473

MojoGrimoire.Parse.withFunctionTypes 17793338211673808306
```
