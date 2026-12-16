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

:::readable MojoGrimoire.Interp.rangeCall (pin := MojoGrimoire.Interp.advanceRange)
*Methods.* The call `r.__iter__()` returns a copy.
The call `r.__next__()` takes an element from `r`.
The call `r.__getitem__(i)` reads the range after evaluating `i`.
Calling `__init__` makes a new range of the receiver's type, leaving
the receiver unchanged. The strided form accepts a fourth argument
giving `idx`. Calling `__deinit__` on a range leaves its value intact.
:::

:::readable MojoGrimoire.Interp.advanceRange MojoGrimoire.Interp.readCursor MojoGrimoire.Interp.writePosition (pin := MojoGrimoire.Interp.rangeProgression) (pin := MojoGrimoire.Core.wrap)
*Taking one element.* Both `next(r)` and `r.__next__()` raise
`StopIteration` if the range is empty, leaving the fields unchanged.
The current element of a finite range is available if it lies before
the end in the direction of the step. The position is `curr` in the
one-argument form and `start` in the other two. The call adds one
to `curr` or `start` for the first two forms, and adds `step` to
`start` for the strided form. For example, the last element of
`range(7, 0, -4)` is 3. Taking it leaves `start` equal to −1.

If the sum crosses an `Int` limit, the stored sum wraps and the
strided range sets `idx` to one. The range stays empty until a
write clears that flag. A subsequent call reads the current fields
again, so changing the bounds of a range with a clear flag can
make another element available.
:::

:::readable MojoGrimoire.Interp.RangeProgression MojoGrimoire.Interp.rangeProgression MojoGrimoire.Interp.listSource (pin := MojoGrimoire.Interp.Value.fromIterable) (pin := MojoGrimoire.Interp.rangeList)
*Traversal.* Every field of a stored range holds an `Int`.
A range with no stride advances by one, from `curr` or
`start` to the excluded end. A strided range is empty if `idx` is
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

MojoGrimoire.Interp.rangeList 5866932185800847786

MojoGrimoire.Interp.Value.fromIterable 5926424936953431232

MojoGrimoire.Interp.RangeProgression 14148074081694526897

MojoGrimoire.Interp.rangeInt 7381177758290840517

MojoGrimoire.Interp.rangeBounds 587671940273447201

MojoGrimoire.Interp.rangeValue 3459769997387821243

MojoGrimoire.Interp.rangeIndex 306499745412648273

MojoGrimoire.Interp.rangeCall 16147918732047952680

MojoGrimoire.Interp.rangeProgression 9063716845151349924

MojoGrimoire.Interp.listSource 6266585593015584162
```
