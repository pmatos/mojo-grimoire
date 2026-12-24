import VersoManual
import MojoGrimoire.Comptime.Request
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which declarations run: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.instanceIdent MojoGrimoire.Comptime.instanceKey
*Definition: one copy for each set of values.* A function or a struct with
parameters is an ordinary function or struct for each set of values that its
parameters take, with a name of its own.
:::

:::readable MojoGrimoire.Comptime.calledByLanguage MojoGrimoire.Comptime.addTask MojoGrimoire.Comptime.stub MojoGrimoire.Comptime.bodyNames MojoGrimoire.Comptime.requestFun MojoGrimoire.Comptime.requestPlain
*Rule: functions that are reached.* `main` is reached, and so is each function
that the code of a reached one calls, once for each set of values of its
parameters, whether or not the call runs. Errors that only values tell, such as
a `comptime assert` that fails, are errors of reached code alone. Within a
function they come in the order of the text, then those of what it calls,
*the last call first*. The methods that the language itself calls, such as
`write_to`, stand in every struct that is reached. A program that reaches a call
of `inlined_assembly` or `llvm_intrinsic` is outside this semantics.
:::

:::readable MojoGrimoire.Comptime.defaultValue MojoGrimoire.Comptime.isMadeInit MojoGrimoire.Comptime.countedKey MojoGrimoire.Comptime.declaredKeys MojoGrimoire.Comptime.copyDefaults MojoGrimoire.Comptime.namedByDefaults
*Rule: the value of a default.* A default value is computed as a constant of the
type of its parameter, in the scope of its declaration: a parameter in brackets
and `Self` have the values that the call gives them. Naming a parameter of the
same function is `valueAsType`, and calling a function that raises is
`raisingCall`. A default value that calls its own function, directly or through
other default values, is `recursiveStruct`. These are errors of the declaration,
whether or not anything calls it. For `a: X = 5`, where the type `X` is a
parameter, whether `5` is an `X` is asked only of a call that leaves `a` out.
:::

:::readable MojoGrimoire.Comptime.setStruct MojoGrimoire.Comptime.installMethod MojoGrimoire.Comptime.callMethod MojoGrimoire.Comptime.requestStruct MojoGrimoire.Comptime.requestMethod MojoGrimoire.Comptime.requestInit MojoGrimoire.Comptime.readOperations
*Rule: structs and methods that are reached.* A struct is reached when
reached code names its type with all its parameters known. Its destructor, its
initializers and the methods that the language calls by an operator, or that a
trait promises, come with it, and so do the cases of an `enum` or a `union`; any
other method is reached when something calls
it, and an initializer with parameters in brackets once for each set of their
values that a call gives. The struct writes itself under the name that says its parameters. So a method of `P[n]` that gives a `P[n + 1]` does no harm until it is
called.
:::

```pins
MojoGrimoire.Comptime.instanceIdent 9804797474500648451

MojoGrimoire.Comptime.instanceKey 17131451075489197517

MojoGrimoire.Comptime.calledByLanguage 12176496177254125736

MojoGrimoire.Comptime.addTask 16390306097663966308

MojoGrimoire.Comptime.stub 8321605584293457641

MojoGrimoire.Comptime.bodyNames 2635075173479120396

MojoGrimoire.Comptime.copyDefaults 13841324362932729973

MojoGrimoire.Comptime.requestFun 6051083459491562848

MojoGrimoire.Comptime.requestPlain 2480256666350284445

MojoGrimoire.Comptime.setStruct 13829556814565452560

MojoGrimoire.Comptime.installMethod 14809827885649231176

MojoGrimoire.Comptime.callMethod 2245902677910792094

MojoGrimoire.Comptime.requestStruct 1479087605241265234

MojoGrimoire.Comptime.requestMethod 16823612464770542094

MojoGrimoire.Comptime.defaultValue 11903944133940832853

MojoGrimoire.Comptime.isMadeInit 15987479498309897805

MojoGrimoire.Comptime.countedKey 1990268200726222766

MojoGrimoire.Comptime.namedByDefaults 902360849212135256

MojoGrimoire.Comptime.requestInit 11764711113083920094

MojoGrimoire.Comptime.readOperations 7575029507616172649

MojoGrimoire.Comptime.declaredKeys 10011847455284485383
```
