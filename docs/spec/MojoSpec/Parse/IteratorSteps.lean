import VersoManual
import MojoGrimoire.Parse.IteratorSteps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The steps of an iterator" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Steps MojoGrimoire.Parse.Steps.held MojoGrimoire.Parse.Steps.moved MojoGrimoire.Parse.Steps.place? MojoGrimoire.Parse.Steps.withVar
*Definition: the steps of an iterator.* What a loop needs from an iterator is
what runs once before it, the test for another element, and what takes one.
An iterator that hands an element on moves it: from one temporary to the
next, as often as its rule says.
:::

:::readable MojoGrimoire.Parse.exitRound MojoGrimoire.Parse.countedDown
*Definition: a round without an element.* An iterator can find that it has no
element left only after it has taken some of those below it. The loop then ends
before the body runs.
:::

:::readable MojoGrimoire.Parse.Steps.taking MojoGrimoire.Parse.Steps.dropping
*Rule: `take` and `drop`.* `take(it, n)` gives the first $`n` elements of `it`,
and `drop(it, n)` those after the first $`n`. When $`n` is less than 1, the
first gives none and the second gives all. `take` takes an element and moves
it twice, and it does not ask `it` for one more than it gives. `drop` moves an
element once. One that it leaves out dies after that move.
:::

:::readable MojoGrimoire.Parse.Steps.takingWhile MojoGrimoire.Parse.Steps.droppingWhile
*Rule: `take_while` and `drop_while`.* `take_while(it, p)` gives the elements of
`it` before the first for which `p` is `False`, and `drop_while(it, p)` gives
that one and all after it. Each takes an element, moves it once and calls `p`
with it. One that is given moves once more, and one that is not given dies.
Once `p` has given `False`, `drop_while` does not call it again.

```
from std.itertools import drop_while, take_while

def small(x: Int) -> Bool:
    return x < 3

def main():
    var xs = [1, 2, 3, 1]
    for x in take_while(xs, small):
        print(x)
    for x in drop_while(xs, small):
        print(x)
```

This program prints 1 and 2, and then 3 and 1.
:::

:::readable MojoGrimoire.Parse.countingSteps MojoGrimoire.Parse.repeatedNames MojoGrimoire.Parse.repeatingSteps
*Rule: `count` and `repeat`.* `count(start, step)` gives `start`,
`start + step`, and so on without end, in the arithmetic of `Int`.
`repeat(x, times=n)` keeps a copy of $`x`, which it moves once, and gives
$`n` copies of that. A value of a type of the program that `repeat` gives to
another iterator is outside the subset.
:::

:::readable MojoGrimoire.Parse.Steps.restarting MojoGrimoire.Parse.Steps.cycling
*Rule: `cycle`.* `cycle(it)` gives the elements of `it`, and starts again at the
first when there are no more. It moves each twice. With no elements in `it` it
gives none.
:::

:::readable MojoGrimoire.Parse.StepMaker MojoGrimoire.Parse.Steps.movingParts MojoGrimoire.Parse.Steps.uses MojoGrimoire.Parse.ProductSteps MojoGrimoire.Parse.productSteps MojoGrimoire.Parse.productOf
*Rule: `product`.* `product(a, b)` gives a tuple of an element of `a` and one of
`b` for every choice of the two. The element of `b` changes first. An element of
`a` is taken, moved twice and kept. For each element of `b`, that one is taken
and moved once, the kept one is copied and its copy moved into the tuple, and
then the one of `b` moves into the tuple. The kept one dies once the next
element of `a` is there, or when `a` has no more. When `b` has no element for
two elements of `a`, the product ends without asking for a third.

`product(a, b, c)` is the product of `a` with `product(b, c)`, and its tuple has
the parts of the inner tuple after the element of `a`. Each part moves three
times more on that way. With four iterables it is the same once again.
:::

:::readable MojoGrimoire.Parse.ForLoop.functions MojoGrimoire.Parse.seenElement
*Rule: loops over functions.* The variable of a loop over a list of functions refers to an element, and a
loop over an iterator that owns its elements gives the function itself. The same holds for indices of
`__mlir_type.index`, but `reversed` gives the indices themselves.
:::

:::readable MojoGrimoire.Parse.changingIterator MojoGrimoire.Parse.Steps.changing
*Rule: `enumerate` changes its list.* `enumerate(xs)` takes $`xs` as a list that may change,
so the loop invalidates the references into $`xs`. So do `cycle(xs)` and `product(xs, ys)`. `zip`, `map`, `filter`, `take` and `drop` do not,
and a loop over a view changes nothing.
:::

```pins
MojoGrimoire.Parse.Steps 11528501984316263504

MojoGrimoire.Parse.Steps.held 9027145661718749877

MojoGrimoire.Parse.Steps.moved 6505146438550247776

MojoGrimoire.Parse.Steps.place? 7253425914905285612

MojoGrimoire.Parse.Steps.withVar 5650769051959017025

MojoGrimoire.Parse.exitRound 12270974525953353632

MojoGrimoire.Parse.countedDown 12862512246783717319

MojoGrimoire.Parse.Steps.taking 2236455731170840461

MojoGrimoire.Parse.Steps.dropping 4159003142029525677

MojoGrimoire.Parse.Steps.takingWhile 1723648775621229998

MojoGrimoire.Parse.Steps.droppingWhile 11453010330091709909

MojoGrimoire.Parse.countingSteps 15753754126271586301

MojoGrimoire.Parse.repeatedNames 6157009271380520404

MojoGrimoire.Parse.repeatingSteps 14307778545148920918

MojoGrimoire.Parse.Steps.restarting 4279088980145649208

MojoGrimoire.Parse.Steps.cycling 12997074661933651372

MojoGrimoire.Parse.StepMaker 445289294801739164

MojoGrimoire.Parse.Steps.movingParts 11940436263237079690

MojoGrimoire.Parse.Steps.uses 8676434539515635580

MojoGrimoire.Parse.ProductSteps 6574393875331939158

MojoGrimoire.Parse.productSteps 8832635122708732599

MojoGrimoire.Parse.productOf 3401205016530380126

MojoGrimoire.Parse.ForLoop.functions 10973960730280250749

MojoGrimoire.Parse.seenElement 9881216111481556168

MojoGrimoire.Parse.changingIterator 16719668944225530837

MojoGrimoire.Parse.Steps.changing 423175832816389550
```
