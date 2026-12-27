import VersoManual
import MojoGrimoire.Parse.LoopRounds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "How long a loop needs its iterator: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ForLoop.counting MojoGrimoire.Parse.ForLoop.unread MojoGrimoire.Parse.ForLoop.needs
*Rule: a loop that only counts.* When the body never uses the name of the loop, nothing refers to the elements. A list that
nothing else needs dies before the first round, and the body may give its variable another list:

```
for x in xs:     # xs dies here
    print("round")
```

So it is with `iter(xs)`, `reversed(xs)`, a slice and an iterator that a variable holds. The name `_` and a pattern keep the
list until the loop ends, and so does an array.

A use in a part of the body that never runs does not count. It is checked all the same, so that to assign to a name
that may not change is an error there too.
:::

:::readable MojoGrimoire.Parse.reachedArm MojoGrimoire.Parse.raisesByType MojoGrimoire.Parse.neverRaises MojoGrimoire.Parse.reachedCond MojoGrimoire.Parse.reachedStmt MojoGrimoire.Parse.reachedBlock
*Definition: the parts of a body that run.* A branch that a literal condition does not take never runs, nor does the body of
`while False`, the right operand of `False and` and of `True or`, or what stands after a `break`, a `continue` or a
`return`. Nor does the arm of a conditional expression that a literal condition does not choose, or the handler of a `try` whose statements cannot raise.
:::

:::readable MojoGrimoire.Parse.assignsTo MojoGrimoire.Parse.blockAssignsTo
*Definition: assignments to a name.* `x = v`, `x.f = v` and `x[i] = v` assign to `x`, in any branch.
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
MojoGrimoire.Parse.reachedArm 4212260952022162227

MojoGrimoire.Parse.raisesByType 303513160309469978

MojoGrimoire.Parse.neverRaises 3615116213726457421

MojoGrimoire.Parse.ForLoop.counting 4413996248584435708

MojoGrimoire.Parse.runsOnce 16605441671825815999

MojoGrimoire.Parse.heldUses 6355148359714654769

MojoGrimoire.Parse.ForLoop.asking 11757152376766165843

MojoGrimoire.Parse.ForLoop.unread 15995718747896172641

MojoGrimoire.Parse.ForLoop.needs 18291173446157360347

MojoGrimoire.Parse.reachedCond 15267428326310727018

MojoGrimoire.Parse.reachedStmt 14786877496851033100

MojoGrimoire.Parse.reachedBlock 5247509883488815047

MojoGrimoire.Parse.assignsTo 5617672254979359881

MojoGrimoire.Parse.blockAssignsTo 1901190005753875398
```
