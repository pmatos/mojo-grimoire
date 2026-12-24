import VersoManual
import MojoGrimoire.Parse.DequeSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of deques" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.dequeSource
*Rule: the ring.* The elements of a deque lie in a ring of places, a power of
two of them.

- There are 64 at first, or the next power of two that is at least `capacity`
  where that is above 0. With `maxlen=m`, where $`m > 0`, there are at
  most as many as $`m + 1` elements need.
- When an element that is added fills the ring, the ring doubles, and every
  element moves once, first to last. `extend` makes room once, for all.
- When `pop`, `popleft` or `remove` leaves at most a quarter of the places in
  use, the ring halves, unless `shrink=False` or it has no more places than its minimum: 64,
  or the next power of two that is at least `min_capacity` where that is above 0. Every
  element moves once.

*Rule: adding and taking.* A deque with $`m` elements and `maxlen=m` destroys
one at the other end before it takes another, but `insert` raises. `pop` and
`popleft` give the last and the first element and raise when there is none.
`insert(i, x)` and `remove(x)` move the elements of the side that is shorter by
one place. The program stops with `indexOutOfBounds` when $`i` is negative or greater than the length.
`reverse` exchanges the elements in pairs, and `rotate(n)` takes $`n`
steps, each of which moves the last element to the front, or $`-n` steps the
other way.
:::

:::readable MojoGrimoire.Parse.copiedDequeSource
*Rule: what copies the elements.* `peek` and `peekleft` give a copy of the last
and the first element, and raise when there is none. `d + e` appends a copy of each element
of $`e` to a copy of $`d`, and `d * n` is $`n` times $`d`. The copy keeps the size of the
ring and `maxlen`, so it may lose elements at its front.
:::

:::readable MojoGrimoire.Parse.equalDequeSource MojoGrimoire.Parse.writtenDequeSource
*Rule: comparing, searching and writing.* These work as for a list: `==`
compares the elements in order, and `in`, `count`, `index` and `remove` compare from
the front. `index` and `remove` raise when no element is equal. A deque is written as
a list is.
:::

```pins

MojoGrimoire.Parse.dequeSource 13616162389796375843

MojoGrimoire.Parse.copiedDequeSource 464084462266081213

MojoGrimoire.Parse.equalDequeSource 8337728184924043123

MojoGrimoire.Parse.writtenDequeSource 15035939911261026036
```
