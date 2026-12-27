import VersoManual
import MojoGrimoire.Interp.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Range values" =>

:::moduleDocs
:::

A range stores a few numbers. A loop or list construction takes a
snapshot of those numbers. Constructing the range alone visits no element.

:::readable MojoGrimoire.Interp.rangeArg MojoGrimoire.Interp.asInteger MojoGrimoire.Interp.asFloat MojoGrimoire.Interp.rangeValue MojoGrimoire.Interp.rangeOf (pin := MojoGrimoire.Interp.integerValue)
*Construction.* Evaluate the bounds from left to right, then read
their values. They all have one type, that of the elements. For integers:

- `range(b)` sets `curr` to zero and `end` to the greater of zero and
  `b`.
- `range(a, b)` sets `start` to `a` and `end` to the greater of
  `a` and `b`.
- `range(a, b, s)` sets `start`, `end` and `step` to `a`, `b` and `s`,
  except that a zero step gives the empty range with fields 0, 0
  and 1. The exhaustion flag `idx` starts at zero.

A range of floating-point numbers stores its three arguments as they are,
with `idx` at zero.
:::

:::readable MojoGrimoire.Interp.rangeIndex (pin := MojoGrimoire.Core.IntKind.rangeIndex) (pin := MojoGrimoire.Core.IntBounds.position) (pin := MojoGrimoire.Core.FloatRange.index)
*An indexed value.* For index `i`, the result is `i`, `start + i`
or `start + i * step`, respectively. Between integers the
arithmetic wraps to the type of the elements: with `Int8` elements,
`range(Int8(100), Int8(120))[50]` is −106. Between floating-point numbers
the product rounds before the sum (`FloatRange.index`). This calculation is
independent of `curr` and `idx`. It also applies to a negative index or one
beyond the last element.
:::

:::readable MojoGrimoire.Interp.rangeLength (pin := MojoGrimoire.Core.IntRange.length) (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Core.IntKind.bounds) (pin := MojoGrimoire.Core.IntBounds.fits) (pin := MojoGrimoire.Core.IntRange.unit) (pin := MojoGrimoire.Core.RangeProgression.strided)
*Remaining length.* Both `len(r)` and `r.__len__()` read the current
fields once, leaving them unchanged. A unit-step range counts up to
the excluded end, wrapping at the signed limit if needed. A strided
range gives zero if exhausted, at the end or pointing away from it.
Otherwise divide the distance by the magnitude of the stride and round
up. A stride set to zero gives zero even when taking another element
would repeat the current value.

For a range of floating-point numbers the start, the end and the step are each
cut to an `Int` before that. So the length may differ from the number of elements:
`len(range(0.0, 1.0, 0.25))` is 0, though the range has four elements, and
`len(range(0.0, 10.0, 2.5))` is 5. Once an element was taken the length is 0. When no `Int`
holds one of the three, the program is outside the subset.

The count is exact when it fits in `Int`, even when the subtraction
would overflow the type of the elements. No traversal is needed. A request above `Int.MAX` is
outside the subset. A later count after taking an element can fit
even if the original range was larger.
:::

:::readable MojoGrimoire.Interp.rangeCall MojoGrimoire.Interp.rangeReceiver (pin := MojoGrimoire.Interp.advanceRange) (pin := MojoGrimoire.Interp.rangeLength)
*Methods.* The call `r.__iter__()` returns a copy.
The call `r.__len__()` gives the remaining length.
The call `r.__next__()` takes an element from `r`.
The call `r.__getitem__(i)` reads the range after evaluating `i`.
Calling `__init__` makes a new range of the receiver's type, leaving
the receiver unchanged. The strided form accepts a fourth argument
giving `idx`. Calling `__deinit__` on a range leaves its value intact.
The receiver may be a range that a call has just made, as in `range(10)[2]`.
:::

:::readable MojoGrimoire.Interp.noneLeft MojoGrimoire.Interp.advanceRange MojoGrimoire.Interp.readCursor MojoGrimoire.Interp.writePosition MojoGrimoire.Interp.writeIdx MojoGrimoire.Interp.floatRangeHasNext (pin := MojoGrimoire.Core.FloatRange.count?) (pin := MojoGrimoire.Core.FloatRange.element) (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Core.IntRange.advance?) (pin := MojoGrimoire.Core.IntRange.unit) (pin := MojoGrimoire.Core.IntRange.hasNext) (pin := MojoGrimoire.Core.IntBounds.position)
*Taking one element.* Both `next(r)` and `r.__next__()` raise
`StopIteration` if the range is empty, leaving the fields unchanged.
The position is `curr` in the one-argument form and `start` in the
other two. In the first two forms an element is available whenever
the position differs from `end`. The call adds one to that position.
In a finite strided range with a clear exhaustion flag, an element is
available before the end in the direction of the step. The call adds `step` to
`start` for the strided form. For example, the last element of
`range(7, 0, -4)` is 3. Taking it leaves `start` equal to −1.

If the sum crosses a limit of the type of the elements, the stored sum wraps. Only the
strided form sets `idx` to one. It stays empty until a
write clears that flag. A subsequent call reads the current fields
again, so changing the bounds of a range with a clear flag can
make another element available.

A range of floating-point numbers instead takes the element at the
position `idx` and adds one to `idx`, so `start` never changes. An element
is available while `idx` is less than the number of elements that the
current fields give. A number of elements above `Int.MAX`, or none, is
outside the subset.
:::

:::readable MojoGrimoire.Interp.rangeList (pin := MojoGrimoire.Core.IntRange.foldr) (pin := MojoGrimoire.Core.IntBounds.fits) (pin := MojoGrimoire.Core.IntKind.bounds) (pin := MojoGrimoire.Interp.integerValue)
*Definition: a range's list.* The list holds the elements of the range
in order, one value wrapped to the integer type of the elements for each
position starting at zero. For example, an integer from $`-2^{63}` through $`2^{63}-1` fits in `Int` unchanged.
When both bounds fit, every element between them fits as well.
The fuel $`f` left at the call bounds the list's length. A range of
more than $`f` elements stops the run with `outOfFuel` before the
list is built.
:::

:::readable MojoGrimoire.Interp.RangeState MojoGrimoire.Interp.rangeProgression MojoGrimoire.Interp.rangeState MojoGrimoire.Interp.listSource (pin := MojoGrimoire.Interp.Value.fromIterable) (pin := MojoGrimoire.Interp.rangeList) (pin := MojoGrimoire.Core.IntRange.unit) (pin := MojoGrimoire.Core.RangeProgression.strided) (pin := MojoGrimoire.Core.IntRange.foldr)
*Traversal.* A stored range holds either integers of one type or
floating-point numbers of one type. Take the integers first. After construction a field write can put the end behind the current
position. For a range without an explicit stride, add $`2^w` to
such an end when forming the progression, where $`w` is the width of the
type. Count up by one to the
excluded end and wrap each value to the type. Thus in `Int` a position of
`Int.MAX` and an end of `Int.MIN + 1` give two elements in order,
`Int.MAX` and `Int.MIN` (Appendix A).

A strided range is empty if `idx` is
nonzero. Otherwise it advances from `start` by `step`. Writing zero
to `step` after construction repeats the first element when `start`
is greater than `end`, or less than it in an unsigned type, and gives no
elements otherwise.
`List[T](r)`, for a range of the integer type `T`, and `xs.__init__(r)` collect all the elements in
order. A repetition with no end exhausts the execution budget.
For a finite source the new list has one slot per element, including
when the source is itself a list with spare capacity. A borrowed
list iterator supplies its original number of elements, reading
their current values in the direction of traversal.
:::

```pins
MojoGrimoire.Interp.writePosition 5237825300598352927

MojoGrimoire.Interp.readCursor 14359296742855638920

MojoGrimoire.Interp.advanceRange 3949150942939899021

MojoGrimoire.Interp.rangeList 9076256450522438015

MojoGrimoire.Interp.Value.fromIterable 15386847418171825076

MojoGrimoire.Interp.rangeValue 14855310512167989527

MojoGrimoire.Interp.rangeIndex 6667656632736425071

MojoGrimoire.Interp.rangeCall 4695334130908937855

MojoGrimoire.Interp.rangeLength 1606646322485346938

MojoGrimoire.Core.IntRange.length 8908310461363323702

MojoGrimoire.Interp.rangeProgression 17174149239844120784

MojoGrimoire.Interp.listSource 4284698888772420725

MojoGrimoire.Core.IntKind.rangeIndex 10370749487470959199

MojoGrimoire.Core.IntRange.advance? 2466843140798741563

MojoGrimoire.Core.IntRange.unit 7102963864985044211

MojoGrimoire.Core.RangeProgression.strided 15996876423554781664

MojoGrimoire.Core.IntRange.foldr 14825081109389698918

MojoGrimoire.Core.IntRange.hasNext 13261181198450487577

MojoGrimoire.Core.IntBounds.position 14101872852544671840

MojoGrimoire.Core.IntKind.bounds 14769557542867983223

MojoGrimoire.Core.IntBounds.fits 15832075025491128436

MojoGrimoire.Interp.rangeArg 8472682543928818599

MojoGrimoire.Interp.asInteger 5806261638006226816

MojoGrimoire.Interp.asFloat 1135458796927453564

MojoGrimoire.Interp.rangeOf 9090091810722550609

MojoGrimoire.Interp.integerValue 11109169796499269420

MojoGrimoire.Interp.writeIdx 1656748759008456016

MojoGrimoire.Interp.floatRangeHasNext 18107128456720170497

MojoGrimoire.Core.FloatRange.count? 9798505246749885684

MojoGrimoire.Core.FloatRange.element 3072847740567748215

MojoGrimoire.Interp.RangeState 12603291138682910143

MojoGrimoire.Interp.rangeState 12023782327815882788

MojoGrimoire.Core.FloatRange.index 11257594788495636286

MojoGrimoire.Interp.noneLeft 14501281883473178861

MojoGrimoire.Interp.rangeReceiver 16798506211568422376
```
