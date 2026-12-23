import VersoManual
import MojoGrimoire.Parse.OwnLoops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over iterators of the program" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.ownLoop? MojoGrimoire.Parse.nextName MojoGrimoire.Parse.TyEnv.loopOver
*Rule: the loop.* `for x in r: b`, where $`r` is a struct of the program, is

```
var it = r.__iter__()
while True:
    try:
        x = it.__next__()
    except:
        break
    b
```

with two hidden variables: one for the iterator, and one that holds the element
until $`x` takes it. All that these statements do, the loop does. $`r` is evaluated
once and passed by the convention of the `self` of `__iter__`, so a temporary dies
right after this call. The iterator dies when no round follows: once `__next__` has
raised, or on the way out by a `break`, a `return` or an error, before the rest of
the body. An error of the body leaves the loop as any error does, a `StopIteration`
too. When `__next__` does not raise, only the body can end the loop.

The loop owns the element. $`x` alone may not change, and `var x` and `ref x` may.
One that the body never reads dies before the body.
:::

:::readable MojoGrimoire.Parse.notAsked? MojoGrimoire.Parse.namedMethods MojoGrimoire.Parse.failing
*Rule: what a loop asks for.* Only the two methods are needed, and no trait. A
struct with no `__iter__` is `missingMethod`, also when it has a `__next__` of its
own, or a `__getitem__` and a `__len__`. Each of the two methods is called on a
value with no argument, so a static one is `arityMismatch`.
:::

:::readable MojoGrimoire.Parse.TyEnv.ownWalkable
*Definition: the loops of the subset.* `__iter__` must give a struct of the program,
and its `__next__` a value and no reference. It may raise `StopIteration` only.
:::

```pins
MojoGrimoire.Parse.TyEnv.ownLoop? 8423872314021609908

MojoGrimoire.Parse.nextName 16100637789658366374

MojoGrimoire.Parse.TyEnv.loopOver 9634610532352034550

MojoGrimoire.Parse.notAsked? 15687874943692254977

MojoGrimoire.Parse.namedMethods 13334122755864873098

MojoGrimoire.Parse.failing 15595395581184601151

MojoGrimoire.Parse.TyEnv.ownWalkable 4087789950750835672
```
