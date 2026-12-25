import VersoManual
import MojoGrimoire.Parse.VariadicValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function values that take any number of arguments or return references: readable blocks" =>

:::moduleDocs
:::

What a value of a type such as `def(*Int) thin -> Int` is, and which other types it converts to.

:::readable MojoGrimoire.Parse.FnParams.unnamedPacks MojoGrimoire.Parse.packType MojoGrimoire.Parse.readsForRefs MojoGrimoire.Parse.typeConverts MojoGrimoire.Parse.sameResult
*Rule: the same type and conversion.* The name of `*xs` is no part of such a type, nor is that of `**k` when
there is no `*xs`. The type converts to one that differs only in the names of parameters that
also take an argument by position, or that has fewer default values. The name of a function whose result is a
reference also converts to a type into whose result that reference converts, but a variable that holds the function
does not. The name of a function whose parameter is only read converts to a type with a `ref` parameter
there (`readsForRefs`). No other function type converts to it:

```
def count(first: Int, *rest: Int) -> Int: ...

var f: def(x: Int, *xs: Int) thin -> Int = count
var g: def(*Int) raises thin -> None = count  # error
```
:::

:::readable MojoGrimoire.Parse.calledStruct
*Definition: the struct of a type.* A type of functions that take any number of arguments, or that return a
reference, stands for a struct. A value of it says which function of the program it is, and its `__call__` has the
parameters, the default values and the result of the type and calls that function with all that it is given. So
a call of the value binds, converts, copies and destroys its arguments as a call of a method does, and a
reference that it returns borrows them as that of a method does.
:::

:::readable MojoGrimoire.Parse.namePart MojoGrimoire.Parse.calledName? MojoGrimoire.Parse.meetsReference MojoGrimoire.Parse.standsForStruct MojoGrimoire.Parse.Ty.called MojoGrimoire.Parse.FnParams.called MojoGrimoire.Parse.Ty.calledTypes MojoGrimoire.Parse.FnParams.calledTypes
*Notation: the struct in the place of the type.* The struct has a name that no program writes, which
tells the type. It stands wherever the program writes the type, also inside another one.
:::

:::readable MojoGrimoire.Parse.Stmt.writtenTypes MojoGrimoire.Parse.Stmt.blockWrittenTypes MojoGrimoire.Parse.programBodies MojoGrimoire.Parse.programTypes MojoGrimoire.Parse.isNamedValue MojoGrimoire.Parse.isMadeInstance MojoGrimoire.Parse.boundReferences MojoGrimoire.Parse.referenceTypes MojoGrimoire.Parse.calledValues MojoGrimoire.Parse.calledFunctions MojoGrimoire.Parse.calledTypes
*Notation: the types and the values of a program.* The types are those that signatures, fields and
declarations of variables write, and those of the functions that some expression names as
a value. An overloaded or generic function is no such value here. One with a `ref` parameter is one only beside a parameter whose type parameter
is bounded by a type with `ref`, as `h` in `def apply[F: def(ref s: S) -> Int](h: F)`. A function
that returns a value is one only beside a function that returns a reference to such a value, since both may have one type.
:::

:::readable MojoGrimoire.Parse.withCalledValues MojoGrimoire.Parse.withFunctionTypes
*Definition: the program with these structs.* A function used as a value gets a second function
that makes the value, and the name, where nothing calls it, is a call of that one.
:::

```pins
MojoGrimoire.Parse.FnParams.unnamedPacks 16748223907142117384

MojoGrimoire.Parse.packType 3016211187761501326

MojoGrimoire.Parse.calledStruct 15584499979434944600

MojoGrimoire.Parse.namePart 13102163092107374576

MojoGrimoire.Parse.calledName? 12218219579448357382

MojoGrimoire.Parse.standsForStruct 3869392133466326248

MojoGrimoire.Parse.Ty.called 10546741897167125282

MojoGrimoire.Parse.FnParams.called 8874442928875013100

MojoGrimoire.Parse.Ty.calledTypes 16316152920461333450

MojoGrimoire.Parse.FnParams.calledTypes 10406066842219291408

MojoGrimoire.Parse.Stmt.writtenTypes 1430286591822736563

MojoGrimoire.Parse.Stmt.blockWrittenTypes 12227761434241911041

MojoGrimoire.Parse.programBodies 13989646426065393865

MojoGrimoire.Parse.programTypes 275326631887361994

MojoGrimoire.Parse.calledValues 9163900090647910300

MojoGrimoire.Parse.calledFunctions 7346851019595327727

MojoGrimoire.Parse.calledTypes 9888124680270007644

MojoGrimoire.Parse.withCalledValues 16502349837428067162

MojoGrimoire.Parse.withFunctionTypes 17793338211673808306

MojoGrimoire.Parse.typeConverts 284982328892908240

MojoGrimoire.Parse.sameResult 9083377275080164042

MojoGrimoire.Parse.isNamedValue 2322084859862420443

MojoGrimoire.Parse.referenceTypes 222669382249470501

MojoGrimoire.Parse.readsForRefs 8152500959890827909

MojoGrimoire.Parse.meetsReference 10146404100133800544

MojoGrimoire.Parse.isMadeInstance 8502738132138857290

MojoGrimoire.Parse.boundReferences 2743094936929373244
```
