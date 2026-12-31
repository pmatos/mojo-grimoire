import VersoManual
import MojoGrimoire.Parse.OwnLoops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over iterators of the program" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.ownLoop? MojoGrimoire.Parse.TyEnv.loopOver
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

A loop over an iterator that a call of `enumerate`, `zip` or a function like them gives walks that value itself, not a copy
(`TyEnv.iteratorValue`). A loop over an iterator that gives references has a rule of its own (`TyEnv.referenceLoop?`).

The loop owns an element that is a value. $`x` alone may not change, and `var x` and `ref x` may. An element that is
a view shows what its type says, whichever name holds it.
One that the body never reads dies before the body.
:::

:::readable MojoGrimoire.Parse.notAsked? MojoGrimoire.Parse.stepless MojoGrimoire.Parse.namedMethods MojoGrimoire.Parse.failing
*Rule: what a loop asks for.* Only the two methods are needed, and no trait. A
struct with no `__iter__` is `missingMethod`, also when it has a `__next__` of its
own, or a `__getitem__` and a `__len__`. So is one whose `__iter__` returns something with no `__next__`, such as a number, a list or
a struct without that method. An error of the value that the loop goes over
comes before that. Each of the two methods is called on a
value with no argument, so a static one is `arityMismatch`. A `__next__` that only an extension declares
does not count.
:::

:::readable MojoGrimoire.Parse.TyEnv.ownWalkable
*Definition: the loops of the subset.* `__iter__` must give a struct of the program,
whose `__next__` may raise `StopIteration` only. Any iterator of the library can be walked.
:::

:::readable MojoGrimoire.Parse.TyEnv.referredElement
*Rule: an element that is a reference.* When `__next__` returns a reference, $`x` names
what it refers to, and nothing is copied. A change through `ref x` is a change there, where
the origin allows it. $`x` alone may not change, and `var x` is a copy. The iterator lives
as long as a reference that it gave is used. When the iterator refers to the value that the
loop goes over, a temporary lives until the loop ends.
:::

```pins
MojoGrimoire.Parse.TyEnv.ownLoop? 16956958400232881499

MojoGrimoire.Parse.TyEnv.loopOver 15430439815950275306

MojoGrimoire.Parse.notAsked? 15687874943692254977

MojoGrimoire.Parse.namedMethods 13334122755864873098

MojoGrimoire.Parse.failing 15595395581184601151

MojoGrimoire.Parse.TyEnv.ownWalkable 5956408807949205319

MojoGrimoire.Parse.TyEnv.referredElement 12337159385006476680

MojoGrimoire.Parse.stepless 3442571228954466028
```
