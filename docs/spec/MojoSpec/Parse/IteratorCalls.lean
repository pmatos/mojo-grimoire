import VersoManual
import MojoGrimoire.Parse.IteratorCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that make iterators" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.IterableCost MojoGrimoire.Parse.backwardRange MojoGrimoire.Parse.TyEnv.iterableCost MojoGrimoire.Parse.costSum MojoGrimoire.Parse.TyEnv.iterablesOwned MojoGrimoire.Parse.TyEnv.productOwned MojoGrimoire.Parse.TyEnv.iterableFor MojoGrimoire.Parse.TyEnv.ownsIterable
*Rule: read or owned.* `enumerate`, `zip`, `map`, `filter` and the functions of
`std.itertools` but `count` and `repeat` each have a version that reads all of
its iterables and one that owns them. A place given to the version that owns
costs 2, and an owned value, such as `xs^` or the result of a call, given to
the one that reads costs 1. The lower sum wins, and equal sums are
`ambiguousCall`. The list that `s.split()` gives is an owned value too, though its views show the text `s`. A slice `xs[a:b]` is a value that only reads its elements, so it costs nothing to own
and 1 to read. A range, and any other iterator that can be copied implicitly, such as `iter(xs)`, `reversed(xs)` or
`s.codepoints()`, can only be read, as can that of `d.take_items()`, and an
iterator that owns the elements it walks can only be owned. One over
`enumerate(xs)`, such as `enumerate(enumerate(xs))`, does not own them. A variable that holds
such an iterator is a place: with `e = enumerate(xs)`, `zip(e, [1])` reads both, `zip(e, [1], [2])` is
`ambiguousCall`, and `zip(e, [1], [2], [3])` owns all and is `implicitCopy`.

So `zip(a, b^)` reads both, and the elements of `b` are copied too. With
three lists, `zip(a, b^, c^)` is `ambiguousCall`, and with four
`zip(a, b^, c^, d^)` owns all. The list `a` is then given without `^`, which
is `implicitCopy` when its type cannot be copied so.
:::

:::readable MojoGrimoire.Parse.sequenceType? MojoGrimoire.Parse.walkedEntries
*Rule: a deque or a linked list.* An iterator function other than `reversed` walks the elements of a deque or a linked list as
it walks those of a list.
:::

:::readable MojoGrimoire.Parse.TyEnv.iteratorCall MojoGrimoire.Parse.unmadeIterators
*Rule: the arguments.*

- `enumerate` takes one iterable, and an `Int` by the name `start`.
- `zip` takes one iterable or more. `zip()` is `ambiguousCall`.
- `map` and `filter` take the iterable first, then a function of one
  parameter of the type of its elements, which does not raise. That of
  `filter` gives a `Bool`.
- `reversed` takes a list, an array or a view whose elements can be copied, a
  dictionary, its `values()` or its `items()`, a deque, or a range. `reversed` of a range of an unsigned integer type
  without a step, and of `reversed` of a range, is `violatedConstraint`. A list literal is `ambiguousCall`.
- `take` and `drop` take an iterable and an `Int`, `take_while` and `drop_while`
  an iterable and a function like that of `filter`, and `cycle` an iterable.
  `product` takes two to four iterables. The version of it that owns takes
  only iterators after the first iterable, and none of these owns elements. The
  version that reads copies each element, also that of a list that no place
  holds. So `product(xs^, count())` moves the elements of `xs` out, and
  `product(xs^, ys^)` copies all elements,
and borrows `xs` and `ys`, which die when nothing uses them any more.
- `count` takes an `Int` to start from and one for the step, which are 0 and 1
  when they are left out. `repeat` takes a value that can be copied, and the
  number of copies by the name `times`. Each has one declaration, so an
  argument that does not fit has the error of a call of a function.

Any other arguments are `noMatchingInit`. When a call inside another one is such an error, it is the inner one that counts.
:::

```pins
MojoGrimoire.Parse.IterableCost 3124795597654632173

MojoGrimoire.Parse.TyEnv.iterableCost 6613240635525103148

MojoGrimoire.Parse.costSum 4217569091430569073

MojoGrimoire.Parse.TyEnv.iterablesOwned 18346427324784553966

MojoGrimoire.Parse.TyEnv.iterableFor 16763057147649367073

MojoGrimoire.Parse.TyEnv.ownsIterable 13028895173326681691

MojoGrimoire.Parse.TyEnv.iteratorCall 5732511775611369276

MojoGrimoire.Parse.sequenceType? 13301431750545738326

MojoGrimoire.Parse.walkedEntries 10178921317741470291

MojoGrimoire.Parse.backwardRange 11009343762440767206

MojoGrimoire.Parse.TyEnv.productOwned 4495937632190064502

MojoGrimoire.Parse.unmadeIterators 10363015144869812249
```
