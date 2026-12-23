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

:::readable MojoGrimoire.Comptime.calledByLanguage MojoGrimoire.Comptime.addTask MojoGrimoire.Comptime.stub MojoGrimoire.Comptime.bodyNames MojoGrimoire.Comptime.copyDefaults MojoGrimoire.Comptime.requestFun MojoGrimoire.Comptime.requestPlain
*Rule: functions that are reached.* `main` is reached, and so is each
function that the code of a reached one calls, once for each set of values of
its parameters, whether or not the call runs. Errors that only values tell,
such as a `comptime assert` that fails, are errors of reached code alone. Within
a function they come in the order of the text, then those of what it calls,
*the last call first*.
:::

:::readable MojoGrimoire.Comptime.setStruct MojoGrimoire.Comptime.installMethod MojoGrimoire.Comptime.callMethod MojoGrimoire.Comptime.requestStruct MojoGrimoire.Comptime.requestMethod
*Rule: structs and methods that are reached.* A struct is reached when
reached code names its type with all its parameters known. Its destructor, its
initializers and the methods that the language calls by an operator, or that a
trait promises, come with it; any other method is reached when something calls
it. So a method of `P[n]` that gives a `P[n + 1]` does no harm until it is
called.
:::

:::readable MojoGrimoire.Comptime.readTask MojoGrimoire.Comptime.drain MojoGrimoire.Comptime.mayCall MojoGrimoire.Comptime.Slot.mayRun MojoGrimoire.Comptime.drainFor
*Definition: the order of expansion.* The bodies that wait are read one by
one until none is left. A constant that calls a function needs its body, and
the bodies that this may run, before the others.
:::

```pins

MojoGrimoire.Comptime.instanceIdent 10464305674517746109

MojoGrimoire.Comptime.instanceKey 17081911237513599064

MojoGrimoire.Comptime.calledByLanguage 18379629485726340832

MojoGrimoire.Comptime.addTask 10669073467834420025

MojoGrimoire.Comptime.stub 3515853308717514196

MojoGrimoire.Comptime.bodyNames 189070142205244594

MojoGrimoire.Comptime.copyDefaults 13748359666851599592

MojoGrimoire.Comptime.requestFun 17718137836257770850

MojoGrimoire.Comptime.requestPlain 8603070384856537922

MojoGrimoire.Comptime.setStruct 10516233275420381827

MojoGrimoire.Comptime.installMethod 11815457070590790634

MojoGrimoire.Comptime.callMethod 15809103447140042346

MojoGrimoire.Comptime.requestStruct 7805578970164773979

MojoGrimoire.Comptime.requestMethod 5735448342311426593

MojoGrimoire.Comptime.readTask 17074417098724472326

MojoGrimoire.Comptime.drain 5602537362033198866

MojoGrimoire.Comptime.mayCall 1039428081230212170

MojoGrimoire.Comptime.Slot.mayRun 1875022562702725375

MojoGrimoire.Comptime.drainFor 2843698598799497474
```
