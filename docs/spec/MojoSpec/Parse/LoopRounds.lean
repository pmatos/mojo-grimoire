import VersoManual
import MojoGrimoire.Parse.LoopRounds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "How long a loop needs its iterator: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ForLoop.counting
*Rule: a loop that only counts.* When the body never uses the name of the loop, nothing refers to the elements. A list that
nothing else needs dies before the first round, and the body may give its variable another list:

```
for x in xs:     # xs dies here
    print("round")
```

So it is with `iter(xs)`, `reversed(xs)`, a slice and an iterator that a variable holds. The name `_` and a pattern keep the
list until the loop ends, and so does an array.
:::

:::readable MojoGrimoire.Parse.runsOnce
*Definition: a loop of one round.* Each way through its body leaves the loop, by `break`, `return` or an
error. A `continue` of the loop is no such way.
:::

:::readable MojoGrimoire.Parse.heldUses MojoGrimoire.Parse.ForLoop.asking
*Rule: a loop of one round.* It needs its iterator for one element alone. First the element makes all its moves. Then what the
iterator still holds dies, before the body: for `zip` in the order of its arguments, for `product` first the element that it
keeps, and then its iterators from the last to the first. An element that `__next__` returns is built under the name of the loop,
with one move less than in a loop that goes on, when the body uses it.
:::

```pins

MojoGrimoire.Parse.ForLoop.counting 15808143772881766723

MojoGrimoire.Parse.runsOnce 16605441671825815999

MojoGrimoire.Parse.heldUses 6355148359714654769

MojoGrimoire.Parse.ForLoop.asking 11757152376766165843
```
