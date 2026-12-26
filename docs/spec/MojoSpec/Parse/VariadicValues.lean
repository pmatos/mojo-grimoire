import VersoManual
import MojoGrimoire.Parse.VariadicValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function values that take any number of arguments or return references: readable blocks" =>

:::moduleDocs
:::

What a value of a type such as `def(*Int) thin -> Int` is, and where it stands in a program.

:::readable MojoGrimoire.Parse.calledStruct
*Definition: the struct of a type.* A type of functions that take any number of arguments, that return a
reference, or that names a type with `*xs` in a parameter or its result, stands for a struct. A value of it says which function of the program it is, and its `__call__` has the
parameters, the default values and the result of the type and calls that function with all that it is given. So
a call of the value binds, converts, copies and destroys its arguments as a call of a method does, and a
reference that it returns borrows them as that of a method does.
:::

:::readable MojoGrimoire.Parse.namePart MojoGrimoire.Parse.calledName? MojoGrimoire.Parse.meetsReference MojoGrimoire.Parse.standsForStruct MojoGrimoire.Parse.Ty.called MojoGrimoire.Parse.FnParams.called MojoGrimoire.Parse.Ty.calledTypes MojoGrimoire.Parse.FnParams.calledTypes
*Notation: the struct in the place of the type.* The struct has a name that no program writes, which
tells the type. It stands wherever the program writes the type, also inside another one. The own type of a function that
names such a type in a parameter or its result has a struct of its own.
:::

:::readable MojoGrimoire.Parse.Stmt.writtenTypes MojoGrimoire.Parse.Stmt.blockWrittenTypes MojoGrimoire.Parse.programBodies MojoGrimoire.Parse.programTypes MojoGrimoire.Parse.isNamedValue MojoGrimoire.Parse.isMadeInstance MojoGrimoire.Parse.boundReferences MojoGrimoire.Parse.referenceTypes MojoGrimoire.Parse.calledValues MojoGrimoire.Parse.calledFunctions MojoGrimoire.Parse.calledTypes MojoGrimoire.Parse.namedCalledTypes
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
MojoGrimoire.Parse.calledStruct 15551504749310495059

MojoGrimoire.Parse.namePart 13102163092107374576

MojoGrimoire.Parse.calledName? 13996256814621777423

MojoGrimoire.Parse.standsForStruct 14569413132375016403

MojoGrimoire.Parse.Ty.called 10546741897167125282

MojoGrimoire.Parse.FnParams.called 8874442928875013100

MojoGrimoire.Parse.Ty.calledTypes 16316152920461333450

MojoGrimoire.Parse.FnParams.calledTypes 10406066842219291408

MojoGrimoire.Parse.Stmt.writtenTypes 1430286591822736563

MojoGrimoire.Parse.Stmt.blockWrittenTypes 12227761434241911041

MojoGrimoire.Parse.programBodies 13989646426065393865

MojoGrimoire.Parse.programTypes 275326631887361994

MojoGrimoire.Parse.calledValues 17604391290002692566

MojoGrimoire.Parse.calledFunctions 7346851019595327727

MojoGrimoire.Parse.calledTypes 9888124680270007644

MojoGrimoire.Parse.withCalledValues 2571604551146335878

MojoGrimoire.Parse.withFunctionTypes 11326486537687239749

MojoGrimoire.Parse.isNamedValue 2322084859862420443

MojoGrimoire.Parse.referenceTypes 222669382249470501

MojoGrimoire.Parse.meetsReference 10146404100133800544

MojoGrimoire.Parse.isMadeInstance 8502738132138857290

MojoGrimoire.Parse.boundReferences 2743094936929373244

MojoGrimoire.Parse.namedCalledTypes 8328917616548916440
```
