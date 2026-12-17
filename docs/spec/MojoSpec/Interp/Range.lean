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

:::readable MojoGrimoire.Interp.rangeIndex (pin := MojoGrimoire.Core.IntKind.rangeIndex) (pin := MojoGrimoire.Core.IntBounds.position)
*An indexed value.* For index `i`, the result is `i`, `start + i`
or `start + i * step`, respectively. The arithmetic wraps as for
`Int`. This calculation is independent of `curr` and `idx`. It
also applies to a negative index or one beyond the last element.
:::

:::readable MojoGrimoire.Interp.rangeLength (pin := MojoGrimoire.Core.IntRange.length) (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Core.IntKind.bounds) (pin := MojoGrimoire.Core.IntBounds.fits) (pin := MojoGrimoire.Core.IntRange.unit) (pin := MojoGrimoire.Core.RangeProgression.strided)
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

:::readable MojoGrimoire.Interp.advanceRange MojoGrimoire.Interp.readCursor MojoGrimoire.Interp.writePosition (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Core.IntRange.advance?) (pin := MojoGrimoire.Core.IntRange.unit) (pin := MojoGrimoire.Core.IntRange.hasNext) (pin := MojoGrimoire.Core.IntBounds.position)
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

:::readable MojoGrimoire.Interp.rangeProgression MojoGrimoire.Interp.listSource (pin := MojoGrimoire.Interp.Value.fromIterable) (pin := MojoGrimoire.Interp.rangeList) (pin := MojoGrimoire.Core.IntRange.unit) (pin := MojoGrimoire.Core.RangeProgression.strided) (pin := MojoGrimoire.Core.IntRange.foldr)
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

MojoGrimoire.Interp.readCursor 6375926315479187441

MojoGrimoire.Interp.advanceRange 7705946447595254629

MojoGrimoire.Interp.rangeList 1198824301903802754

MojoGrimoire.Interp.Value.fromIterable 14058194490248659001

MojoGrimoire.Interp.rangeInt 7381177758290840517

MojoGrimoire.Interp.rangeBounds 587671940273447201

MojoGrimoire.Interp.rangeValue 3459769997387821243

MojoGrimoire.Interp.rangeIndex 14762616361542515595

MojoGrimoire.Interp.rangeCall 4902755472712098734

MojoGrimoire.Interp.rangeLength 1222275615731334814

MojoGrimoire.Core.IntRange.length 674827993674443275

MojoGrimoire.Interp.rangeProgression 14123367396329351154

MojoGrimoire.Interp.listSource 15139238250207602993

MojoGrimoire.Core.IntKind.rangeIndex 14060903424140411381

MojoGrimoire.Core.IntRange.advance? 6343130024982588761

MojoGrimoire.Core.IntRange.unit 16159984945676703313

MojoGrimoire.Core.RangeProgression.strided 16883737462748768113

MojoGrimoire.Core.IntRange.foldr 5779595200346373441

MojoGrimoire.Core.IntRange.hasNext 14319086674143674963

MojoGrimoire.Core.IntBounds.position 13748053019653927803

MojoGrimoire.Core.IntKind.bounds 17871543328869035876

MojoGrimoire.Core.IntBounds.fits 6990494559881874258
```
