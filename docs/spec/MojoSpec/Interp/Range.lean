import VersoManual
import MojoGrimoire.Interp.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Range values" =>

:::moduleDocs
:::

A range stores a few integers. Each traversal takes a snapshot of
those integers. Constructing the range alone visits no element.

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

:::readable MojoGrimoire.Interp.rangeCall
*Methods.* The call `r.__iter__()` returns a copy.
Calling `__init__` makes a new range of the receiver's type, leaving
the receiver unchanged. The strided form accepts a fourth argument
giving `idx`. Calling `__deinit__` on a range leaves its value intact.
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
when the source is itself a list with spare capacity.
:::

```pins
MojoGrimoire.Interp.rangeList 5866932185800847786

MojoGrimoire.Interp.Value.fromIterable 11881704025942971007

MojoGrimoire.Interp.RangeProgression 14148074081694526897

MojoGrimoire.Interp.rangeInt 7381177758290840517

MojoGrimoire.Interp.rangeBounds 587671940273447201

MojoGrimoire.Interp.rangeValue 3459769997387821243

MojoGrimoire.Interp.rangeCall 16354989859477619464

MojoGrimoire.Interp.rangeProgression 1139947592357836862

MojoGrimoire.Interp.listSource 12614550795881147664
```
