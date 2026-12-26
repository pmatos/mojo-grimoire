import VersoManual
import MojoGrimoire.Parse.IteratorSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What each iterator does" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.listIterSource MojoGrimoire.Parse.copiedIterElement MojoGrimoire.Parse.measuredIterSource
*Rule: an iterator over a list.* It holds a pointer to a list, an array, a
dictionary or a set, or a view, its position, and the number of elements that there were
when it was made. `__next__` gives a reference to the next element, and raises
`StopIteration` after that number. An element that the list gets later is not
met. Where a value is asked for, the element is copied. The `len` of one over a view is the number of elements
that are left.
:::

:::readable MojoGrimoire.Parse.ownedIterSource MojoGrimoire.Parse.ownedKeySource MojoGrimoire.Parse.optionalIterSource MojoGrimoire.Parse.ownedOptionalSource
*Rule: an iterator that owns elements.* It holds a list, a dictionary or an
`Optional`, and gives the elements themselves. Those that it still holds die with
it. An `Optional` is walked like a list of one element or none: the iterator
holds a copy of it, moved twice, or the `Optional` itself.
:::

:::readable MojoGrimoire.Parse.takenEntrySource
*Rule: the iterator of `take_items`.* It holds a pointer to the dictionary and the number of a place in its
order, 0 at first. `__next__` goes on to the next place that is not empty, takes the pair there out of the
dictionary, and stands behind it. With no pair left in the dictionary, or none behind the place where it stands, it raises
`StopIteration`. In the first case it stays where it is.

So a pair added after the iterator was made is met. An operation that packs the order in between
(`MojoGrimoire.Core.HashTable.withRoom`), or a new value for the dictionary, moves the pairs to earlier
places, and the iterator misses those before the place where it stands:

```
def main() raises:
    var d: Dict[Int, Int] = {1: 2, 3: 4}
    var it = d.take_items()
    _ = next(it)
    d = {7: 8, 9: 10}
    print(next(it).key)  # 9
    print(len(d))  # 1
```
:::

:::readable MojoGrimoire.Parse.reversedRangeSource MojoGrimoire.Parse.reversedFloatSource
*Rule: `reversed` of a range.* The iterator has the fields `start`, `end` and
`step`. For integers `start` is the next value, `end` the last one and `step` the
distance between two, which is above 0. For floating-point numbers they are those of the
range. It has elements by index, and a `len`, which is 0 for floating-point numbers.
:::

:::readable MojoGrimoire.Parse.enumerateIterSource MojoGrimoire.Parse.ZipPart MojoGrimoire.Parse.zipIterSource MojoGrimoire.Parse.mapIterSource MojoGrimoire.Parse.filterIterSource
*Rule: the functions of the prelude.* Each iterator owns those it asks. To give
one element,

- `enumerate(it)` takes one from `it`, moves it once, and moves it into the tuple with the
  count;
- `zip(a, …)` takes one from each in turn and moves it three times, and then moves each into the tuple;
- `map(it, f)` takes one, moves it once, and calls `f` with it;
- `filter(it, f)` takes one, moves it once, and calls `f` with it. When `f` gives
  `False` the element dies and the next one is taken. Otherwise it moves once more.
:::

:::readable MojoGrimoire.Parse.takeIterSource MojoGrimoire.Parse.dropIterSource MojoGrimoire.Parse.takeWhileIterSource MojoGrimoire.Parse.dropWhileIterSource MojoGrimoire.Parse.cycleIterSource MojoGrimoire.Parse.countIterSource MojoGrimoire.Parse.repeatIterSource
*Rule: the functions of `std.itertools`.*

- `take(it, n)` moves each element twice. An `n` below 1 gives none.
- `drop(it, n)` moves each once. The first call leaves out `n` elements, each of
  which moves once and dies.
- `take_while(it, p)` and `drop_while(it, p)` move each element once, call `p`
  with it, and move once more what they give.
- `cycle(it)` holds a copy of `it`, from which it starts again at the end. It moves each
  element twice. When `it` gives nothing, it raises `StopIteration`.
- `count(start, step)` never ends.
- `repeat(x, times=n)` holds a copy of `x`, moved once, and gives copies of that.
:::

:::readable MojoGrimoire.Parse.functionInits
*Rule: what a function does with an iterator that it is given.* It copies the iterator when it reads, and moves it
when it owns. The iterator that it makes takes this value by one more move, and in a `zip` by two. An `Optional` takes the place of an iterator there: the
function makes the iterator from it, and then moves that in the same way.
:::

:::readable MojoGrimoire.Parse.productIterSource MojoGrimoire.Parse.flatIterSource
*Rule: `product`.* `product(a, b)` holds one element of `a`, which it moved twice, and walks a
copy of `b`. Each tuple gets a copy of the held element, made after that of `b` was taken and moved. When the copy
of `b` ends, the product makes the next copy of `b` and then asks `a`. The held element dies once `a` has given the next one. `product(a, b, c)` is
`product(a, product(b, c))` with the elements of its tuples in one.
It copies or moves all three before it makes the first pair.
:::

:::readable MojoGrimoire.Parse.copiedIterSource MojoGrimoire.Parse.movedIterSource
*Rule: an iterator is iterable.* `iter(it)` gives a copy of `it` when it can be
copied, and otherwise `it` itself, which the caller gives away with `it^`. An iterator
that no variable holds is never copied.
:::

:::readable MojoGrimoire.Parse.nextIterSource MojoGrimoire.Parse.boundsIterSource MojoGrimoire.Parse.takenIterSource MojoGrimoire.Parse.listedIterSource MojoGrimoire.Parse.testedIterSource
*Rule: what an iterator is asked for.*

- `next(it)` moves the element once more than `__next__` does.
- `it.bounds()` gives the least number of elements that are left, and the most if there is one.
- `it.count()` and `it.nth(n)` own the iterator and take elements to the end, or up to the one
  after `n` others, which `nth` gives in an `Optional`. A negative `n` ends the run.
- `List(it)` makes a copy of `it` that says how many elements there are at least, reserves room for them, and
  walks another copy. Each element moves three times.
- `any(it)` and `all(it)` take elements until the answer is known.
:::

```pins
MojoGrimoire.Parse.listIterSource 4517525261061302585

MojoGrimoire.Parse.copiedIterElement 308756227382776095

MojoGrimoire.Parse.ownedIterSource 17490222742432061704

MojoGrimoire.Parse.ownedKeySource 9079796791421571308

MojoGrimoire.Parse.optionalIterSource 15101419783768357256

MojoGrimoire.Parse.ownedOptionalSource 12862486633719242282

MojoGrimoire.Parse.reversedRangeSource 14217191241361404284

MojoGrimoire.Parse.reversedFloatSource 15351110663414245942

MojoGrimoire.Parse.enumerateIterSource 1678277788053264211

MojoGrimoire.Parse.zipIterSource 13685636734910557076

MojoGrimoire.Parse.mapIterSource 18050602018848352228

MojoGrimoire.Parse.filterIterSource 12904479501663768479

MojoGrimoire.Parse.takeIterSource 10611900435762571328

MojoGrimoire.Parse.dropIterSource 9458186216874018213

MojoGrimoire.Parse.takeWhileIterSource 9082590314666592275

MojoGrimoire.Parse.dropWhileIterSource 13407129231337223070

MojoGrimoire.Parse.cycleIterSource 3953132886965484931

MojoGrimoire.Parse.countIterSource 6356798721178065581

MojoGrimoire.Parse.repeatIterSource 13806575099798755051

MojoGrimoire.Parse.productIterSource 10085585423724530784

MojoGrimoire.Parse.flatIterSource 1718531899733403065

MojoGrimoire.Parse.copiedIterSource 1396797421546304854

MojoGrimoire.Parse.movedIterSource 17086686911529796600

MojoGrimoire.Parse.nextIterSource 14134335111609295809

MojoGrimoire.Parse.boundsIterSource 13972735565124566247

MojoGrimoire.Parse.takenIterSource 12722490608055076507

MojoGrimoire.Parse.listedIterSource 9996102447589911397

MojoGrimoire.Parse.testedIterSource 10994773347897285536

MojoGrimoire.Parse.functionInits 11113836919840349197

MojoGrimoire.Parse.measuredIterSource 7897217096556228129

MojoGrimoire.Parse.ZipPart 11412641514738166113

MojoGrimoire.Parse.takenEntrySource 17136091569318939137
```
