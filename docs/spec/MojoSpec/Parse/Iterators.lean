import VersoManual
import MojoGrimoire.Parse.Iterators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over iterators of iterators" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.valueLoop MojoGrimoire.Parse.TyEnv.leafSteps MojoGrimoire.Parse.iterated? MojoGrimoire.Parse.TyEnv.steps
*Rule: what one element costs.* The loop asks the outer iterator, which asks
those it was made from.

- A list or an array that is read gives a copy of the element. One that is
  owned gives the element itself, moved out.
- A range gives its next value.
- `enumerate(it)` takes an element of `it`, moves it once, and makes the
  tuple of the count and the element, which moves it again. The count is an
  `Int` that starts at 0 or at `start`.
- `zip(a, …)` takes an element of each in turn, and moves each three times
  before it asks the next one, and once more into the tuple. When one has
  no further element, the loop ends, and the elements already taken in this
  round die.
- `map(it, f)` takes an element of `it`, moves it once, and calls `f` with
  it. An element that `f` only reads dies after the call.
- `filter(it, f)` takes an element of `it`, moves it once, and calls `f`
  with it. When `f` gives `False` the element dies and the next one is
  taken. Otherwise it moves once more.
- `reversed(r)` of a range gives the values of $`r` from the last one to the
  first. The range keeps its start and its step, so
  `reversed(range(1, 10, 3))` gives 7, 4 and 1.
- The functions of `std.itertools` have the steps of the section before.
:::

:::readable MojoGrimoire.Parse.TyEnv.coveredBinding
*Definition: the loops a binding covers.* `for var` and `for ref` are in
the subset over a range, `for var` over a list or an array, and `for ref`
over a list or an array that the loop borrows, a place or a reference that a
call returns.
A view is one of these: `for ref` goes through the elements that it shows.
:::

:::readable MojoGrimoire.Parse.lacksIter MojoGrimoire.Parse.iteratorLeaves MojoGrimoire.Parse.outsideIterator MojoGrimoire.Parse.iteratorOutside MojoGrimoire.Parse.TyEnv.walkable MojoGrimoire.Parse.TyEnv.bindable
*Definition: the loops in the subset.* A loop over a value whose type has no
`__iter__` (`lacksIter`), such as a number, a vector, a function, a file or the name of a type, is
in the subset, and is rejected there as a call of the missing method. So is one over a
call that takes no such arguments. A loop with `for ref` over an iterator that makes its elements names a value of the round's own.
:::

:::readable MojoGrimoire.Parse.changingIterator MojoGrimoire.Parse.Steps.changing
*Rule: `enumerate` changes its list.* `enumerate(xs)` takes $`xs` as a list that may change,
so the loop invalidates the references into $`xs`. So do `cycle(xs)` and `product(xs, ys)`. `zip`, `map`, `filter`, `take` and `drop` do not,
and a loop over a view changes nothing.
:::

:::readable MojoGrimoire.Parse.TyEnv.heldPlaces MojoGrimoire.Parse.TyEnv.sharedPlace? MojoGrimoire.Parse.sharedPlace MojoGrimoire.Parse.TyEnv.clash MojoGrimoire.Parse.failsFirst
*Rule: one list twice.* An iterator refers to the places that it walks. That
of `enumerate(xs)`, `cycle(xs)`, `product(xs, ys)`, `reversed(xs)` or of a slice
can change `xs`, if `xs` can change; the other functions only read it. An iterator made of
others refers to what they refer to. Two arguments of one `zip` that refer to
places that overlap are `argumentExclusivity` when one of them can change its
place. So `zip(xs, enumerate(xs))` is an error, and `zip(xs, xs)` is not. The same
holds for `product`, which also takes no list beside another iterator over it:
`product(xs, xs)` has a meaning, where both only read `xs`, and `product(xs, take(xs, 1))` is an error. A parameter that is a view of a list
that may change counts as that list, so `zip(p, p)` is an error too. An argument that fits no declaration comes before this error.
:::

:::readable MojoGrimoire.Parse.namedElement MojoGrimoire.Parse.TyEnv.anyLoop MojoGrimoire.Parse.TyEnv.forLoop
*Rule: the name of an element.* What the iterator gives belongs to the round.
A plain name is that value, with no further move when the body reads the name
itself, and cannot change it. The
names of a pattern refer to the parts of the tuple. `for var` gives variables
that may change.
:::

:::readable MojoGrimoire.Parse.ForLoop.plain
*Rule: a loop over views without `var`.* No assignment can change the name of the loop. For a character or
a byte that the text is cut into, the loop holds the value in a variable that the program cannot name, and gives it
to the name from there.
:::

```pins
MojoGrimoire.Parse.TyEnv.anyLoop 13764133816663012531

MojoGrimoire.Parse.TyEnv.valueLoop 15629886805812385388

MojoGrimoire.Parse.TyEnv.leafSteps 18163231323608064367

MojoGrimoire.Parse.iterated? 9983428792546604273

MojoGrimoire.Parse.TyEnv.steps 9340368550184703911

MojoGrimoire.Parse.iteratorLeaves 16012816725639989862

MojoGrimoire.Parse.outsideIterator 16406341600821254906

MojoGrimoire.Parse.iteratorOutside 14138070042290240420

MojoGrimoire.Parse.TyEnv.heldPlaces 11116042771903262515

MojoGrimoire.Parse.TyEnv.sharedPlace? 1807287580121799687

MojoGrimoire.Parse.TyEnv.walkable 15798806042684985778

MojoGrimoire.Parse.TyEnv.bindable 1103183459091891368

MojoGrimoire.Parse.TyEnv.coveredBinding 15425879039836424992

MojoGrimoire.Parse.namedElement 1040071708660889007

MojoGrimoire.Parse.TyEnv.forLoop 5108855528310361604

MojoGrimoire.Parse.ForLoop.plain 17664002416836663524

MojoGrimoire.Parse.lacksIter 16473727845348721860

MojoGrimoire.Parse.changingIterator 16719668944225530837

MojoGrimoire.Parse.Steps.changing 423175832816389550

MojoGrimoire.Parse.sharedPlace 17770696312716831499

MojoGrimoire.Parse.TyEnv.clash 320378659456490479

MojoGrimoire.Parse.failsFirst 4402041139184127890
```
