import VersoManual
import MojoGrimoire.Parse.WrongTargets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Targets that find no place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.targetValue MojoGrimoire.Parse.placeless
*Definition: a target as a value.* A target that finds no place
({name}`MojoGrimoire.Parse.TyEnv.findsNone`) is the value that it is elsewhere. Storing into it is
an `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.wrongTargets MojoGrimoire.Parse.readParts
*Rule: what is wrong in such a target.* It is read as a value, so an unknown name in
it is an `unknownVariable`. When nothing is wrong in it, storing into it is
an `immutablePlace`. In braces, only what they hold is read. A tuple with one such
part is one value: all its parts are read, and `_` is an `unknownVariable` there,
unless the pattern declares a name.
:::

:::readable MojoGrimoire.Parse.TyEnv.wrongTarget? MojoGrimoire.Parse.TyEnv.wrongCall? MojoGrimoire.Parse.TyEnv.holdsValue
*Rule: which error comes first.* A call without a word before it is read before the
value, and so is one among the parts of a tuple. After `var` or `ref`, in braces and in a tuple, the value comes first. A value that
is no tuple does not fit a tuple of targets, `typeMismatch`, and a pattern that
declares names and has another number of parts gives the first name no type,
`invalidType`. In a `for`, a part in brackets that finds no place comes before the
error that a wrong length may raise.

A target that finds its place late takes the value into a variable first. So
`var f(x) = g()` calls `g`, then `f`, and then stores.
:::

:::readable MojoGrimoire.Parse.loopedValue MojoGrimoire.Parse.placeInLoop MojoGrimoire.Parse.partValue MojoGrimoire.Parse.partName? MojoGrimoire.Parse.declaredNames MojoGrimoire.Parse.TyEnv.readsPart MojoGrimoire.Parse.TyEnv.isLoopValue MojoGrimoire.Parse.TyEnv.loopReads MojoGrimoire.Parse.TyEnv.loopValue
*Rule: a tuple in a `for` that is one value.* When a part of the pattern finds no place, or is an
expression that reads a name which the pattern declares, the whole tuple is one value. Its parts are
read in the order of the text. A name declared before a part is there a value of no known type:

```
for (a, 1) in [(1, 2)]: pass           # immutablePlace
for (_, 1) in [(1, 2)]: pass           # unknownVariable: _ is no value
for (a, nosuch + 1) in [(1, 2)]: pass  # unknownVariable
```

A tuple in the pattern has to fit its part of the element first, and one that only declares names
is no value, `noMatchingInit`, as in `for (1, (b, c)) in xs`.
:::

:::readable MojoGrimoire.Parse.loopMisfit
*Rule: a pattern in a `for` that does not fit.* The names of the pattern have no type,
`invalidType`, when the element is a tuple of another length. A pattern that declares no name and
is one value fails as a value instead.
:::

```pins

MojoGrimoire.Parse.fieldOfCall? 8886861124053969278

MojoGrimoire.Parse.TyEnv.findsNone 11072865938510221617

MojoGrimoire.Parse.targetValue 17267647147465615372

MojoGrimoire.Parse.wrongTargets 5510161679932162630

MojoGrimoire.Parse.readParts 17589469283041505247

MojoGrimoire.Parse.TyEnv.wrongTarget? 9287351435560713695
```
