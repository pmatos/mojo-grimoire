import VersoManual
import MojoGrimoire.Parse.WrongTargets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Targets that find no place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.fieldOfCall? MojoGrimoire.Parse.TyEnv.findsNone MojoGrimoire.Parse.targetValue
*Definition: a target that finds no place.* `1`, `a + 1`, a call that returns a
value, and a field of what such a call returns are values of their own. Nothing
can be stored into them.
:::

:::readable MojoGrimoire.Parse.wrongTargets MojoGrimoire.Parse.readParts
*Rule: what is wrong in such a target.* It is read as a value, so an unknown name in
it is an `unknownVariable`. When nothing is wrong in it, storing into it is
an `immutablePlace`. In braces, only what they hold is read. A tuple with one such
part is one value: all its parts are read, and `_` is an `unknownVariable` there,
unless the pattern declares a name.
:::

:::readable MojoGrimoire.Parse.TyEnv.wrongTarget?
*Rule: which error comes first.* A call without a word before it is read before the
value. After `var` or `ref`, in braces and in a tuple, the value comes first. A value that
is no tuple does not fit a tuple of targets, `typeMismatch`, and a pattern that
declares names and has another number of parts gives the first name no type,
`invalidType`. In a `for`, a part in brackets that finds no place comes before the
error that a wrong length may raise.

A target that finds its place late takes the value into a variable first. So
`var f(x) = g()` calls `g`, then `f`, and then stores.
:::

:::readable MojoGrimoire.Parse.bracketFunctions MojoGrimoire.Parse.TyEnv.functionTarget?
*Rule: a function among several targets.* `x, chr = 1, 2` cannot store into `chr`, which is `immutablePlace`. For a function of
the prelude with parameters in brackets, such as `print`, the error is that it has no value without them.
:::

```pins
MojoGrimoire.Parse.fieldOfCall? 8886861124053969278

MojoGrimoire.Parse.TyEnv.findsNone 11072865938510221617

MojoGrimoire.Parse.targetValue 17267647147465615372

MojoGrimoire.Parse.wrongTargets 5510161679932162630

MojoGrimoire.Parse.readParts 17589469283041505247

MojoGrimoire.Parse.TyEnv.wrongTarget? 17086606579089826480

MojoGrimoire.Parse.bracketFunctions 6590602200634038518

MojoGrimoire.Parse.TyEnv.functionTarget? 5563339699112181880
```
