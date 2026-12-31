import VersoManual
import MojoGrimoire.Comptime.Request
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which declarations run: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.addTask MojoGrimoire.Comptime.signature MojoGrimoire.Comptime.requestFun MojoGrimoire.Comptime.requestPlain
*Rule: functions that are reached.* `main` is reached, and so is each function
that the code of a reached one calls, once for each set of values of its
parameters, whether or not the call runs. Errors that only values tell, such as
a `comptime assert` that fails, are errors of reached code alone. Within a
function they come in the order of the text, then those of what it calls,
*the last call first*. A function that is given closures is reached once for
each set of them, since each has a type of its own. The methods that the
language itself calls, such as `write_to`, stand in every struct that is
reached. A function that asks about the layout of a type or runs an instruction
of the machine gets its body for each set of values. A program that reaches an
instruction that has no meaning here is outside this semantics, though one that calls the
system has a meaning. Also outside is a program that gives a function `type_of(e)` as a type, unless the type of $`e` is known by then.
With a function on paths comes its form for a `String`.
:::

:::readable MojoGrimoire.Comptime.withSelfTy MojoGrimoire.Comptime.withSelf MojoGrimoire.Comptime.selfName MojoGrimoire.Comptime.calledIn MojoGrimoire.Comptime.installMethod MojoGrimoire.Comptime.callMethod MojoGrimoire.Comptime.mostInstances MojoGrimoire.Comptime.requestStruct MojoGrimoire.Comptime.requestMethod MojoGrimoire.Comptime.requestInit MojoGrimoire.Comptime.readOperations
*Rule: structs and methods that are reached.* A struct is reached when
reached code names its type with all its parameters known. Its destructor, its
initializers and the methods that the language calls by an operator, or that a
trait promises, with the `bounds` of an `Iterator`, come with it, and so do the cases of an `enum` or a `union`; any other method, and an initializer with parameters
in brackets of its own, is reached when something calls
it. The struct writes itself under the name that says its parameters. So a method of `P[n]` that gives a `P[n + 1]` does no harm until it is
called. In a struct with parameters, its own name as the type of a parameter, such
as the receiver, is `Self`, with the origins that the receiver has. A closure in a method keeps `Self` as the type of the method's receiver, so its own receiver
has the closure's name.
A loop, `in` or a `with` calls a method that the program does not name, and so does what writes or hashes a value. When
several have that name and one has parameters in brackets, this specification does
not cover the struct (`calledByFit`). An `__exit__` with a parameter for an error is no obstacle
(`errorExitOf`).
An operator of `P[n]` that gives a `P[n + 1]`
needs ever more structs: such a program is outside this semantics, after
`mostInstances` of them.
:::

:::readable MojoGrimoire.Comptime.readTask MojoGrimoire.Comptime.drainFor
*Definition: the order of expansion.* The bodies that wait are read one by
one (`drain`). A constant that calls a function needs its body, and
the bodies that this may run, before the others.
:::

```pins
MojoGrimoire.Comptime.selfName 6851403333555694376

MojoGrimoire.Comptime.addTask 8593392529539342394

MojoGrimoire.Comptime.requestFun 11286053157852400563

MojoGrimoire.Comptime.requestPlain 3765981065597449628

MojoGrimoire.Comptime.installMethod 17948023112400985845

MojoGrimoire.Comptime.requestStruct 6501042983744529767

MojoGrimoire.Comptime.requestMethod 3374690134039433586

MojoGrimoire.Comptime.callMethod 4180040303622043728

MojoGrimoire.Comptime.signature 4654701159532102078

MojoGrimoire.Comptime.withSelf 12159366886742609444

MojoGrimoire.Comptime.withSelfTy 5157732180873622497

MojoGrimoire.Comptime.requestInit 5166060439788818557

MojoGrimoire.Comptime.calledIn 15691668759741839749

MojoGrimoire.Comptime.mostInstances 3711830000592913950

MojoGrimoire.Comptime.readOperations 7575029507616172649

MojoGrimoire.Comptime.readTask 10953499864851961735

MojoGrimoire.Comptime.drainFor 1847815391740034050
```
