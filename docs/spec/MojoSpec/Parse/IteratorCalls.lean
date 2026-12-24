import VersoManual
import MojoGrimoire.Parse.IteratorCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that make iterators" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.IterableCost MojoGrimoire.Parse.TyEnv.iterableCost MojoGrimoire.Parse.costSum MojoGrimoire.Parse.TyEnv.iterablesOwned MojoGrimoire.Parse.TyEnv.iterableFor MojoGrimoire.Parse.TyEnv.ownsIterable
*Rule: read or owned.* `enumerate`, `zip`, `map` and `filter` each have a
version that reads all of its iterables and one that owns them. A place given
to the version that owns costs 2, and an owned value, such as `xs^` or the
result of a call, given to the one that reads costs 1. The lower sum wins,
and equal sums are `ambiguousCall`. A range, and `reversed` of one, can only
be read, and an iterator that owns the elements it walks can only be owned.
One over `enumerate(xs)`, such as `enumerate(enumerate(xs))`, does not own them.

So `zip(a, b^)` reads both, and the elements of `b` are copied too. With
three lists, `zip(a, b^, c^)` is `ambiguousCall`, and with four
`zip(a, b^, c^, d^)` owns all. The list `a` is then given without `^`, which
is `implicitCopy` when its type cannot be copied so.
:::

:::readable MojoGrimoire.Parse.sequenceType? MojoGrimoire.Parse.walkedEntries
*Rule: a deque or a linked list.* An iterator function other than `reversed` walks the elements of a deque or a linked list as
it walks those of a list.
:::

:::readable MojoGrimoire.Parse.TyEnv.iteratorCall
*Rule: the arguments.*

- `enumerate` takes one iterable, and an `Int` by the name `start`.
- `zip` takes one iterable or more. `zip()` is `ambiguousCall`.
- `map` and `filter` take the iterable first, then a function of one
  parameter of the type of its elements, which does not raise. That of
  `filter` gives a `Bool`.
- `reversed` takes a list, an array or a view whose elements can be copied, or a
  range of a signed integer type. A list literal is `ambiguousCall`.

Any other arguments are `noMatchingInit`.
:::

```pins

MojoGrimoire.Parse.IterableCost 3124795597654632173

MojoGrimoire.Parse.TyEnv.iterableCost 10830777567033438025

MojoGrimoire.Parse.costSum 4217569091430569073

MojoGrimoire.Parse.TyEnv.iterablesOwned 18346427324784553966

MojoGrimoire.Parse.TyEnv.iterableFor 11942235849175753989

MojoGrimoire.Parse.TyEnv.ownsIterable 17452071673708197613

MojoGrimoire.Parse.TyEnv.iteratorCall 10419672452065286142

MojoGrimoire.Parse.sequenceType? 13301431750545738326

MojoGrimoire.Parse.walkedEntries 10178921317741470291
```
