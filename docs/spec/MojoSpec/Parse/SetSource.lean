import VersoManual
import MojoGrimoire.Parse.SetSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of sets" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.setSource MojoGrimoire.Parse.endedSetSource
*Rule: what every set has.* An element moves twice on its way into the set. One that is taken out moves once.
When the table is built anew, every element moves twice, in the order of the places.

- `s.add(x)` stores $`x`. An equal element is replaced, dies and leaves its
  place in the order to $`x`. `s.insert(x)` does the same and gives the old
  element, if any.
- `s.remove(x)` destroys the element that equals $`x`, or raises
  `DictKeyError` when there is none, where `s.discard(x)` does nothing.
- `s.pop()` moves out the element that was stored last, and raises when
  there is none.
- `s.clear()` destroys every element and keeps the size of the table.
- `s^.deinit_with(f)` ends $`s` and calls `f` with each element, which moves once, in the order of
  the places in the table. An element that `f` only borrows dies after its call.
- `len(s)` is the number of elements, $`s` is true when it has one, and
  `x in s` looks for an element that equals $`x`.
:::

:::readable MojoGrimoire.Parse.copiedSetSource
*Rule: what takes another set.* Only a set whose elements can be copied has
these.

- `a | b` is a copy of $`a` that then stores a copy of each element of $`b`.
  `a & b` holds copies of the elements of $`a` that are in $`b`, `a - b`
  copies of the others, and `a ^ b` those of `a - b` and then of `b - a`.
  `union`, `intersection`, `difference` and `symmetric_difference` are the
  same.
- `a |= b` stores copies of the elements of $`b` in $`a`, `a -= b` destroys
  the elements of $`a` that are in $`b`, and `a ^= b` replaces $`a` by
  `a ^ b`. `a &= b` replaces $`a` by copies of the elements of $`b` that are
  in $`a` when $`b` has fewer elements than $`a`, and otherwise destroys
  the elements that are not in $`b`, after copying them.
- `a <= b` and `a.issubset(b)` say whether each element of $`a` is in $`b`,
  and `a < b` also asks that $`b` has more. `a == b` holds when both have
  the same elements in any order, and `a.isdisjoint(b)` when they share
  none.
- `Set(xs)` of a list stores a copy of each of its elements in order.
:::

:::readable MojoGrimoire.Parse.setLiteralSource MojoGrimoire.Parse.containsSource MojoGrimoire.Parse.writtenSetSource
*Rule: literals, searches and writing.* A set literal evaluates its elements
in order, and then stores a copy of each. A search in a list, an array or a
tuple compares its elements with the value in order, up to the first that
equals it. A set is written as `{a, b}`, in the order in which its elements
were first stored, and its elements are written as those of a list are.
:::

```pins
MojoGrimoire.Parse.setSource 16631165531423252319

MojoGrimoire.Parse.copiedSetSource 2186450422028905084

MojoGrimoire.Parse.setLiteralSource 14476571327285061249

MojoGrimoire.Parse.containsSource 8637806059486823512

MojoGrimoire.Parse.writtenSetSource 15566527671572502866

MojoGrimoire.Parse.endedSetSource 9916714639169607657
```
