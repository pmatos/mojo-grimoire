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

:::readable MojoGrimoire.Comptime.setStruct MojoGrimoire.Comptime.withSelf MojoGrimoire.Comptime.installMethod MojoGrimoire.Comptime.callMethod MojoGrimoire.Comptime.neverExit MojoGrimoire.Comptime.requestStruct MojoGrimoire.Comptime.requestMethod
*Rule: structs and methods that are reached.* A struct is reached when
reached code names its type with all its parameters known. Its destructor, its
initializers and the methods that the language calls by an operator, or that a
trait promises, come with it; any other method is reached when something calls
it. The struct writes itself under the name that says its parameters. So a method of `P[n]` that gives a `P[n + 1]` does no harm until it is
called. In a struct with parameters, its own name as the type of a parameter, such
as the receiver, is `Self`.
An operator, a loop or a `with` calls a method that the program does not name. When
several have that name and one has parameters in brackets, this specification does
not cover the struct. An `__exit__` that no `with` calls is no obstacle: one whose
bound is a trait such as `Writable`, which not every error has, or one beside an
`__exit__` that takes an error of a written type.
:::

:::readable MojoGrimoire.Comptime.readTask MojoGrimoire.Comptime.drain MojoGrimoire.Comptime.mayCall MojoGrimoire.Comptime.Slot.mayRun MojoGrimoire.Comptime.drainFor
*Definition: the order of expansion.* The bodies that wait are read one by
one until none is left. A constant that calls a function needs its body, and
the bodies that this may run, before the others.
:::

```pins
MojoGrimoire.Comptime.instanceIdent 9804797474500648451

MojoGrimoire.Comptime.instanceKey 17131451075489197517

MojoGrimoire.Comptime.calledByLanguage 12176496177254125736

MojoGrimoire.Comptime.addTask 16390306097663966308

MojoGrimoire.Comptime.stub 4627069483560461051

MojoGrimoire.Comptime.bodyNames 2635075173479120396

MojoGrimoire.Comptime.copyDefaults 5911642526544133810

MojoGrimoire.Comptime.requestFun 6051083459491562848

MojoGrimoire.Comptime.requestPlain 2480256666350284445

MojoGrimoire.Comptime.setStruct 13829556814565452560

MojoGrimoire.Comptime.installMethod 17816860157444359274

MojoGrimoire.Comptime.callMethod 2245902677910792094

MojoGrimoire.Comptime.requestStruct 9530814186239491118

MojoGrimoire.Comptime.requestMethod 11006219742613295004

MojoGrimoire.Comptime.readTask 1128513138131600846

MojoGrimoire.Comptime.drain 5596963616545546507

MojoGrimoire.Comptime.mayCall 2684821139519972312

MojoGrimoire.Comptime.Slot.mayRun 3863575423728255131

MojoGrimoire.Comptime.drainFor 1959489068271116203

MojoGrimoire.Comptime.defaultValue 11903944133940832853

MojoGrimoire.Comptime.isMadeInit 15987479498309897805

MojoGrimoire.Comptime.countedKey 1990268200726222766

MojoGrimoire.Comptime.namedByDefaults 902360849212135256

MojoGrimoire.Comptime.declaredKeys 10011847455284485383

MojoGrimoire.Comptime.withSelf 8667157945310209179

MojoGrimoire.Comptime.neverExit 17656419039097270386
```
