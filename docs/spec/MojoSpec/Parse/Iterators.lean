import VersoManual
import MojoGrimoire.Parse.Iterators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over iterators of iterators" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.iteratorFunctions MojoGrimoire.Parse.iteratorCallee MojoGrimoire.Parse.iteratorCallee? MojoGrimoire.Parse.iteratorTy MojoGrimoire.Parse.iteratorElement?
*Definition: iterators of iterables.* `enumerate`, `zip`, `map` and `filter`
make an iterator from others, as those of `std.itertools` do, and `reversed`
makes one from a list, an array or a range. Such an iterator either owns what it walks or only reads it, and
it has a type for its elements. It is met only in the head of a `for`.
:::

:::readable MojoGrimoire.Parse.keptArgument MojoGrimoire.Parse.givenArgument MojoGrimoire.Parse.reversedArgument MojoGrimoire.Parse.reversingMethod MojoGrimoire.Parse.typedArgument
*Definition: what an iterator does with its argument.* An owned list or array
that is only read is kept until the loop ends. A place that is to be owned
is taken by the iterator. `reversed` keeps a list or an array that no place
holds in the same way, and walks it by reference. `reversed` of a view walks
what the view shows, and keeps nothing.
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
`__iter__` (`lacksIter`), such as a number, a vector, a function or the name of a type, is
in the subset, and is rejected there as a call of the missing method. An iterator of others as a value,
held in a variable or given to a function, is outside the subset.
:::

:::readable MojoGrimoire.Parse.changingIterator
*Rule: `enumerate` changes its list.* `enumerate(xs)` takes $`xs` as a list that may change,
so the loop invalidates the references into $`xs`. A loop over a view changes nothing. `zip`, `map` and `filter` do not.
:::

:::readable MojoGrimoire.Parse.TyEnv.heldPlaces MojoGrimoire.Parse.TyEnv.sharedPlace?
*Rule: one list twice.* An iterator refers to the places that it walks. That
of `enumerate(xs)`, `cycle(xs)`, `product(xs, ys)`, `reversed(xs)` or of a slice
can change `xs`, if `xs` can change; the other functions only read it. An iterator made of
others refers to what they refer to. Two arguments of one `zip` that refer to
places that overlap are `argumentExclusivity` when one of them can change its
place. So `zip(xs, enumerate(xs))` is an error, and `zip(xs, xs)` is not. The same
holds for `product`, which also takes no list beside another iterator over it:
`product(xs, xs)` has a meaning and `product(xs, take(xs, 1))` is an error.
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

MojoGrimoire.Parse.TyEnv.anyLoop 4889522519408563542

MojoGrimoire.Parse.iteratorFunctions 4355069358586481974

MojoGrimoire.Parse.iteratorCallee 6257681306445826005

MojoGrimoire.Parse.iteratorCallee? 11808544578236486536

MojoGrimoire.Parse.iteratorTy 17651689534325310771

MojoGrimoire.Parse.iteratorElement? 4052521723696568150

MojoGrimoire.Parse.keptArgument 16501998850036644516

MojoGrimoire.Parse.givenArgument 673396548863436299

MojoGrimoire.Parse.reversedArgument 13758563501732870234

MojoGrimoire.Parse.reversingMethod 903202648463551642

MojoGrimoire.Parse.typedArgument 11543560207119734629

MojoGrimoire.Parse.TyEnv.valueLoop 2683457437546544407

MojoGrimoire.Parse.TyEnv.leafSteps 18163231323608064367

MojoGrimoire.Parse.iterated? 13135849711279192345

MojoGrimoire.Parse.TyEnv.steps 11474381191748583135


MojoGrimoire.Parse.iteratorLeaves 16012816725639989862

MojoGrimoire.Parse.outsideIterator 16406341600821254906

MojoGrimoire.Parse.iteratorOutside 14138070042290240420

MojoGrimoire.Parse.TyEnv.heldPlaces 11116042771903262515

MojoGrimoire.Parse.TyEnv.sharedPlace? 17361598562592137377

MojoGrimoire.Parse.TyEnv.walkable 2657024058965550292

MojoGrimoire.Parse.TyEnv.bindable 8941681142615342199

MojoGrimoire.Parse.TyEnv.coveredBinding 15425879039836424992


MojoGrimoire.Parse.namedElement 15175936285368971068

MojoGrimoire.Parse.TyEnv.forLoop 5108855528310361604

MojoGrimoire.Parse.ForLoop.plain 17664002416836663524

MojoGrimoire.Parse.lacksIter 1404098583168371367

MojoGrimoire.Parse.changingIterator 16719668944225530837

```
