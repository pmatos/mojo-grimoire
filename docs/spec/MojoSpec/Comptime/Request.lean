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

:::readable MojoGrimoire.Comptime.calledByLanguage MojoGrimoire.Comptime.addTask MojoGrimoire.Comptime.stub MojoGrimoire.Comptime.signature MojoGrimoire.Comptime.bodyNames MojoGrimoire.Comptime.requestFun MojoGrimoire.Comptime.requestPlain
*Rule: functions that are reached.* `main` is reached, and so is each function
that the code of a reached one calls, once for each set of values of its
parameters, whether or not the call runs. Errors that only values tell, such as
a `comptime assert` that fails, are errors of reached code alone. Within a
function they come in the order of the text, then those of what it calls,
*the last call first*. A function that is given closures is reached once for
each set of them, since each has a type of its own. The methods that the language itself calls, such as
`write_to`, stand in every struct that is reached. A program that reaches a call
of `inlined_assembly` or `llvm_intrinsic` is outside this semantics. With a
function on paths comes its form for a `String`.
:::

:::readable MojoGrimoire.Comptime.calledIn MojoGrimoire.Comptime.setStruct MojoGrimoire.Comptime.installMethod MojoGrimoire.Comptime.callMethod MojoGrimoire.Comptime.mostInstances MojoGrimoire.Comptime.requestStruct MojoGrimoire.Comptime.requestMethod
*Rule: structs and methods that are reached.* A struct is reached when
reached code names its type with all its parameters known. Its destructor, its
initializers and the methods that the language calls by an operator, or that a
trait promises, come with it, and so do the cases of an `enum` or a `union`; any
other method is reached when something calls it. The struct writes itself
under the name that says its parameters. So a method of `P[n]` that gives a
`P[n + 1]` does no harm until it is called. An operator of `P[n]` that gives one
needs ever more structs: such a program is outside this semantics, after
`mostInstances` of them.
:::

:::readable MojoGrimoire.Comptime.readTask MojoGrimoire.Comptime.drain MojoGrimoire.Comptime.writesValue MojoGrimoire.Comptime.mayCall MojoGrimoire.Comptime.reachable MojoGrimoire.Comptime.Slot.mayRun MojoGrimoire.Comptime.drainFor
*Definition: the order of expansion.* The bodies that wait are read one by
one until none is left. A constant that calls a function needs its body, and
the bodies that this may run, before the others. A constant that prints nothing
does not need `write_to`, so the `write_to` of a struct may name the constants of
that struct.
:::

```pins
MojoGrimoire.Comptime.instanceIdent 9804797474500648451

MojoGrimoire.Comptime.instanceKey 17131451075489197517

MojoGrimoire.Comptime.calledByLanguage 12176496177254125736

MojoGrimoire.Comptime.addTask 16390306097663966308

MojoGrimoire.Comptime.stub 15964998547712929246

MojoGrimoire.Comptime.bodyNames 12644834369614107284

MojoGrimoire.Comptime.requestFun 14365359061412683930

MojoGrimoire.Comptime.requestPlain 3765981065597449628

MojoGrimoire.Comptime.setStruct 13829556814565452560

MojoGrimoire.Comptime.installMethod 10328844475858840414

MojoGrimoire.Comptime.callMethod 2245902677910792094

MojoGrimoire.Comptime.requestStruct 18009886634957677055

MojoGrimoire.Comptime.requestMethod 5762142434054089095

MojoGrimoire.Comptime.readTask 10673292113999148393

MojoGrimoire.Comptime.drain 5596963616545546507

MojoGrimoire.Comptime.mayCall 378725730993807550

MojoGrimoire.Comptime.Slot.mayRun 8025726998401458142

MojoGrimoire.Comptime.drainFor 11354566458951447042

MojoGrimoire.Comptime.signature 4654701159532102078

MojoGrimoire.Comptime.calledIn 15691668759741839749

MojoGrimoire.Comptime.mostInstances 3711830000592913950

MojoGrimoire.Comptime.writesValue 12862985960329144170

MojoGrimoire.Comptime.reachable 17311537834669364064
```
