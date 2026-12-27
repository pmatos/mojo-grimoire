import VersoManual
import MojoGrimoire.Parse.IteratorTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of iterators" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.iteratorOf MojoGrimoire.Parse.isIteratorTy MojoGrimoire.Parse.borrowedIterator? MojoGrimoire.Parse.ownsElements
*Definition: the type of an iterator.* It names the kind of iterator and the
types of what it holds: the iterators it asks, a function, or a value. What
points to a list, an array or a dictionary names its origin too, so the iterators over
two lists have two types, and one variable cannot hold first the one and then the other.
A range is an iterator itself. A `zip` names the iterators that it
copied by `copy()` in the same way. An iterator owns elements when one that it holds does.
:::

:::readable MojoGrimoire.Parse.referenceIterators MojoGrimoire.Parse.givesReferences MojoGrimoire.Parse.reversedWalk?
*Definition: iterators that give references.* Those over a list, an array, a view, a
dictionary or a set that a place holds do, from the first element or from the last. For a
dictionary there is one kind for the keys, one for the values and one for the entries. `reversed` takes `d.values()`
and `d.items()` too.
:::

:::readable MojoGrimoire.Parse.collectionEntry? MojoGrimoire.Parse.collectionPart? MojoGrimoire.Parse.collectionElem? MojoGrimoire.Parse.programIterable? MojoGrimoire.Parse.iteratorElem?
*Definition: what an iterable gives.* A list, an array and a view give their elements, a
dictionary its keys, a set, a deque and a linked list their elements, and an `Optional` the
value that it holds. A struct that declares `Iterable` gives what `__next__` of its iterator gives,
when that is no reference. An iterator gives what its own `__next__` gives.
:::

:::readable MojoGrimoire.Parse.walkedParts? MojoGrimoire.Parse.takeText MojoGrimoire.Parse.boundTexts MojoGrimoire.Parse.leastText MojoGrimoire.Parse.optionalWalk? MojoGrimoire.Parse.iteratorTraits MojoGrimoire.Parse.iteratorDecl
*Rule: the struct of an iterator.* Each type of an iterator is a struct with the fields and the methods of
its kind.

- An iterator over what a place holds, and one over a range, is `ImplicitlyCopyable`. One
  made of others is `Copyable`, so only `copy()` copies it, when all of these can be copied. One that
  owns elements cannot be copied, but for that of an `Optional` whose value can.
- *Bounds.* Over a list both are the number of elements left. `filter` has at least 0 and at most what it
  walks, and `take(it, n)` at most `n`. `drop(it, n)` has `n` fewer, and `zip` the least of all
  iterators that have a bound. `cycle`, `count`, `take_while`, `drop_while` and `repeat` have at least 0, and no most.
  `product(a, b)` has the number of `a` times that of `b`, and what is left of the present round.
- The iterator of `d.take_items()` is copied only by `copy()`, and it is `Iterable` but not `IterableOwned`. It has at
  least 0 elements, and no most.
- An iterator over a text is `ImplicitlyCopyable`, and it only reads the text. It has no bounds but for that of `bytes`,
  whose bounds are the number of bytes left.
- *Traits.* Each iterator is `Movable`, `Deinitable` and an `Iterator`. One that is copied implicitly is `Iterable`. One that only
  `copy()` copies is `Iterable` and `IterableOwned`, and one that nothing copies `IterableOwned` alone. An iterator over a text or a
  view is also `Sized`. `reversed(r)` of a range $`r` is `Sized` and `TrivialRegisterPassable`, and `count()` is
  `TrivialRegisterPassable`.
- An iterator of values that can be tested for truth can be given to `any` and `all`.
:::

```pins
MojoGrimoire.Parse.iteratorOf 3327463947580101353

MojoGrimoire.Parse.isIteratorTy 6170087286815577973

MojoGrimoire.Parse.ownsElements 1196265593346121534

MojoGrimoire.Parse.referenceIterators 3832454833060414925

MojoGrimoire.Parse.givesReferences 1247298726469621242

MojoGrimoire.Parse.reversedWalk? 13294605990612532450

MojoGrimoire.Parse.collectionEntry? 2400786186484572043

MojoGrimoire.Parse.collectionPart? 3932703184218456331

MojoGrimoire.Parse.collectionElem? 18087998069340208498

MojoGrimoire.Parse.programIterable? 1054021174693681740

MojoGrimoire.Parse.iteratorElem? 7898102569123027826

MojoGrimoire.Parse.walkedParts? 6375964035062797696

MojoGrimoire.Parse.takeText 5957908947239186239

MojoGrimoire.Parse.boundTexts 8287599181034546275

MojoGrimoire.Parse.leastText 11092676978096403021

MojoGrimoire.Parse.iteratorDecl 15270320777855563438

MojoGrimoire.Parse.borrowedIterator? 5200966545477946788

MojoGrimoire.Parse.optionalWalk? 15184756755005492807

MojoGrimoire.Parse.iteratorTraits 5344009336082949758
```
