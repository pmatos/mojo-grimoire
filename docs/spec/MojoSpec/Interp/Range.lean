import VersoManual
import MojoGrimoire.Interp.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Range values" =>

:::moduleDocs
:::

A range stores a few integers. A loop or list construction takes a
snapshot of those integers. Constructing the range alone visits no element.

:::readable MojoGrimoire.Interp.rangeInt MojoGrimoire.Interp.rangeBounds MojoGrimoire.Interp.rangeValue
*Construction.* Evaluate the bounds from left to right, then read
their values as `Int` arguments.

- `range(b)` sets `curr` to zero and `end` to the greater of zero and
  `b`.
- `range(a, b)` sets `start` to `a` and `end` to the greater of
  `a` and `b`.
- `range(a, b, s)` sets `start`, `end` and `step` to `a`, `b` and `s`,
  except that a zero step gives the empty range with fields 0, 0
  and 1. The exhaustion flag `idx` starts at zero.
:::

:::readable MojoGrimoire.Interp.rangeIndex (pin := MojoGrimoire.Core.wrap)
*An indexed value.* For index `i`, the result is `i`, `start + i`
or `start + i * step`, respectively. The arithmetic wraps as for
`Int`. This calculation is independent of `curr` and `idx`. It
also applies to a negative index or one beyond the last element.
:::

:::readable MojoGrimoire.Interp.rangeLength (pin := MojoGrimoire.Core.IntRange.length) (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Interp.rangeIntFits)
*Remaining length.* Both `len(r)` and `r.__len__()` read the current
fields once, leaving them unchanged. A unit-step range counts up to
the excluded end, wrapping at the signed limit if needed. A strided
range gives zero if exhausted, at the end or pointing away from it.
Otherwise divide the distance by the magnitude of the stride and round
up. A stride set to zero gives zero even when taking another element
would repeat the current value.

The count is exact when it fits in `Int`, even when the subtraction
would overflow. No traversal is needed. A request above `Int.MAX` is
outside the subset. A later count after taking an element can fit
even if the original range was larger.
:::

:::readable MojoGrimoire.Interp.rangeCall (pin := MojoGrimoire.Interp.advanceRange) (pin := MojoGrimoire.Interp.rangeLength)
*Methods.* The call `r.__iter__()` returns a copy.
The call `r.__len__()` gives the remaining length.
The call `r.__next__()` takes an element from `r`.
The call `r.__getitem__(i)` reads the range after evaluating `i`.
Calling `__init__` makes a new range of the receiver's type, leaving
the receiver unchanged. The strided form accepts a fourth argument
giving `idx`. Calling `__deinit__` on a range leaves its value intact.
:::

:::readable MojoGrimoire.Interp.advanceRange MojoGrimoire.Interp.readCursor MojoGrimoire.Interp.writePosition (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Core.wrap)
*Taking one element.* Both `next(r)` and `r.__next__()` raise
`StopIteration` if the range is empty, leaving the fields unchanged.
The position is `curr` in the one-argument form and `start` in the
other two. In the first two forms an element is available whenever
the position differs from `end`. The call adds one to that position.
In a finite strided range with a clear exhaustion flag, an element is
available before the end in the direction of the step. The call adds `step` to
`start` for the strided form. For example, the last element of
`range(7, 0, -4)` is 3. Taking it leaves `start` equal to −1.

If the sum crosses an `Int` limit, the stored sum wraps. Only the
strided form sets `idx` to one. It stays empty until a
write clears that flag. A subsequent call reads the current fields
again, so changing the bounds of a range with a clear flag can
make another element available.
:::

:::readable MojoGrimoire.Interp.RangeProgression MojoGrimoire.Interp.rangeProgression MojoGrimoire.Interp.listSource (pin := MojoGrimoire.Interp.Value.fromIterable) (pin := MojoGrimoire.Interp.rangeList) (pin := MojoGrimoire.Interp.rangeIntFits) (pin := MojoGrimoire.Core.wrap)
*Traversal.* Every field of a stored range holds an `Int`.
After construction a field write can put the end behind the current
position. For a range without an explicit stride, add $`2^{64}` to
such an end when forming the progression. Count up by one to the
excluded end and wrap each value to `Int`. Thus a position of
`Int.MAX` and an end of `Int.MIN + 1` give two elements in order,
`Int.MAX` and `Int.MIN` (Appendix A).

A strided range is empty if `idx` is
nonzero. Otherwise it advances from `start` by `step`. Writing zero
to `step` after construction repeats the first element when `start`
is greater than `end` and gives no elements otherwise.
`List[Int](r)` and `xs.__init__(r)` collect all the elements in
order. A repetition with no end exhausts the execution budget.
For a finite source the new list has one slot per element, including
when the source is itself a list with spare capacity. A borrowed
list iterator supplies its original number of elements, reading
their current values in the direction of traversal.
:::

```pins
MojoGrimoire.Interp.writePosition 10984158372297333679

MojoGrimoire.Interp.readCursor 15569866676754632018

MojoGrimoire.Core.wrap 5192640480932598721

MojoGrimoire.Interp.advanceRange 3164415190948506833

MojoGrimoire.Interp.rangeList 14113298785258477163

MojoGrimoire.Interp.rangeIntFits 16860456495175695699

MojoGrimoire.Interp.Value.fromIterable 5926424936953431232

MojoGrimoire.Interp.RangeProgression 14148074081694526897

MojoGrimoire.Interp.rangeInt 7381177758290840517

MojoGrimoire.Interp.rangeBounds 587671940273447201

MojoGrimoire.Interp.rangeValue 3459769997387821243

MojoGrimoire.Interp.rangeIndex 306499745412648273

MojoGrimoire.Interp.rangeCall 2449540754704978248

MojoGrimoire.Interp.rangeLength 9918333570223663771

MojoGrimoire.Core.IntRange.length 674827993674443275

MojoGrimoire.Interp.rangeProgression 12951418016023378603

MojoGrimoire.Interp.listSource 6472722441952556827
```
