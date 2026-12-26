import VersoManual
import MojoGrimoire.Parse.Gathered
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A list of what an iterable gives" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.gatherLoop? MojoGrimoire.Parse.gatheredName MojoGrimoire.Parse.TyEnv.gathered? MojoGrimoire.Parse.TyEnv.gathers
*Definition: iterables that a loop reads.* `List(e)` takes the elements of
$`e` in the order in which a loop over $`e` visits them. The type of the list
is that of the elements, and in `List[T](e)` it must be $`T`, or the call is
`noMatchingInit`. The elements are copied, so they need a copy; keys of a type
parameter have none that is proven (`givesKeys`). A dictionary
gives its keys, and `d.keys()`, `d.values()`, `d.items()` and `reversed` of a
range what a loop over them visits. What `enumerate`, `zip`
and `map` give is walked as an iterator that a variable holds is (`TyEnv.iterValue?`).
:::

:::readable MojoGrimoire.Parse.TyEnv.ownGathered? MojoGrimoire.Parse.TyEnv.ownGatherLoop MojoGrimoire.Parse.BodyScope.gatherOwn
*Rule: a struct of the program.* `List(r)` takes the elements of a struct of the program
that declares `Iterable`. Without that trait it is `noMatchingInit`, also when a loop could go over $`r`. It is

```
var s = r.__iter__()
s.bounds()
var h = List[T]()
for var x in r:
    h.append(x^)
```

where $`s` dies at once, and `bounds` is asked only of an iterator that has one of its own.
So `__iter__` runs twice. $`r` is evaluated once and lives until the loop has ended.
An element that `__next__` returns as a value is moved to the list, through two more variables, which only a
move initializer of the program shows. One that it returns a reference to is copied. In both cases the
type of the elements needs a copy.
:::

:::readable MojoGrimoire.Parse.BodyScope.gather
*Rule: making the list.* The list of such an iterable is a hidden variable that
the loop fills before the statement that holds the call:

```
var h = List[T]()
for x in e:
    h.append(x.copy())
```
:::

```pins
MojoGrimoire.Parse.TyEnv.gatherLoop? 12355703130673271184

MojoGrimoire.Parse.gatheredName 8586417806079708936

MojoGrimoire.Parse.TyEnv.gathered? 2561939389084494689

MojoGrimoire.Parse.TyEnv.gathers 3232689465044317720

MojoGrimoire.Parse.BodyScope.gather 11519213454227240644

MojoGrimoire.Parse.TyEnv.ownGathered? 14360322439694636588

MojoGrimoire.Parse.TyEnv.ownGatherLoop 14689108976162939348

MojoGrimoire.Parse.BodyScope.gatherOwn 11358269574364776156
```
