import VersoManual
import MojoGrimoire.Core.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Integer ranges" =>

:::moduleDocs
:::

An integer progression describes the mathematical positions of a
range loop, the elements collected in `List[Int](r)` from a range
`r`, and the positions taken by a strided slice. See *Range values*
for the conversion between a stored range and its progression.

:::readable MojoGrimoire.Core.IntRange MojoGrimoire.Core.IntRange.ofArgs
*Definition: the bounds of a range.* A range has a start $`a`, an end
$`b` and a step $`s`. The call `range(b)` starts at zero and takes steps
of one. The call `range(a, b)` gives the start as well. The call
`range(a, b, s)` also gives the step. No other number of arguments fits.
:::

:::readable MojoGrimoire.Core.IntRange.length
*Definition: the size of a progression.* A positive step counts up to but
excludes the end. A negative step counts down to but excludes the end.
The progression is empty if the step is zero, the bounds are equal or the step
leads away from the end. Otherwise its size is the distance between the
bounds divided by the magnitude of the step, rounded up. This count can
exceed the largest $`\mathsf{Int}`.
:::

:::readable MojoGrimoire.Core.IntRange.get MojoGrimoire.Core.IntRange.get?
*Definition: an element of a progression.* At position $`k`, counting from zero,
the mathematical value is $`a + k s`. It lies between the bounds of
the progression. A position at or beyond its size has no element. Indexing
a range value directly has its own arithmetic rule.
:::

:::readable MojoGrimoire.Core.IntRange.unit (pin := MojoGrimoire.Core.IntKind.width)
*Unit steps.* A range with no explicit stride stops on equality.
A field write can put the end behind the current position. In this
case add $`2^w` to the end of the mathematical progression, where
$`w` is the width of the element type. For example, with `Int8`
elements a position of 127 and an end of −127 give two positions,
127 and 128.
:::

:::readable MojoGrimoire.Core.RangeProgression MojoGrimoire.Core.RangeProgression.strided (pin := MojoGrimoire.Core.IntKind.signed)
*Explicit strides.* With a clear exhaustion flag, a nonzero step
gives a finite progression. Writing zero to `step` can give an
endless repetition of the current position. For a signed element
type this happens when the start is greater than the end. For an
unsigned type it happens when the start is less than the end.
In all other cases a zero step gives no elements.
:::

:::readable MojoGrimoire.Core.IntBounds MojoGrimoire.Core.IntKind.bounds MojoGrimoire.Core.IntBounds.fits MojoGrimoire.Core.IntBounds.position MojoGrimoire.Core.IntRange.foldr (pin := MojoGrimoire.Core.IntKind.width) (pin := MojoGrimoire.Core.IntKind.signed) (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.ScalarInt.toInt)
*Emitted values.* For a signed element type a value fits in the
interval $`[-2^{w-1}, 2^{w-1})`. For an unsigned type the interval
is $`[0, 2^w)`. Each interval excludes its upper bound.
A position outside the interval wraps modulo
$`2^w` into that interval. Thus the two `Int8` positions above
give the elements 127 and −128. If both bounds fit, every position
of the progression already fits.
:::

:::readable MojoGrimoire.Core.IntKind.rangeIndex (pin := MojoGrimoire.Core.IntBounds.position)
*Indexed values.* For any integer index $`i`, wrap $`a + i s` to
the element type, even if the range has no element at that position.
The one-argument form uses zero for $`a` even after taking a step.
:::

:::readable MojoGrimoire.Core.IntRange.hasNext MojoGrimoire.Core.RangeCursor MojoGrimoire.Core.IntRange.advance? (pin := MojoGrimoire.Core.RangeForm) (pin := MojoGrimoire.Core.IntBounds.position)
*Taking an element.* A finite progression has another element
when the current position lies strictly before the end in the
direction of the step. Taking it returns the current position.
A direct call advances by the entire step, even past the end.
A loop advances its private copy only as far as the end. In either
case the new position wraps to the element type. Only a direct
call on a range with an explicit stride sets the exhaustion flag
when the new position wraps.
:::

```pins
MojoGrimoire.Core.IntRange 14853974271219506241

MojoGrimoire.Core.IntRange.ofArgs 12943564576168305868

MojoGrimoire.Core.IntRange.length 8908310461363323702

MojoGrimoire.Core.IntRange.get 17385568241581420380

MojoGrimoire.Core.IntRange.get? 2458619547362345291

MojoGrimoire.Core.IntRange.unit 7102963864985044211

MojoGrimoire.Core.IntKind.width 3161502578893315509

MojoGrimoire.Core.RangeProgression 9162678108600664349

MojoGrimoire.Core.RangeProgression.strided 15996876423554781664

MojoGrimoire.Core.IntKind.signed 17426817736479646240

MojoGrimoire.Core.ScalarInt.ofInt 693476954959724768

MojoGrimoire.Core.ScalarInt.toInt 3700864193637525134

MojoGrimoire.Core.IntKind.rangeIndex 10370749487470959199

MojoGrimoire.Core.IntRange.hasNext 13261181198450487577

MojoGrimoire.Core.RangeCursor 8181615361272542955

MojoGrimoire.Core.IntRange.advance? 2466843140798741563

MojoGrimoire.Core.RangeForm 12828672632570302964

MojoGrimoire.Core.IntRange.foldr 14825081109389698918

MojoGrimoire.Core.IntBounds 6459001041082251797

MojoGrimoire.Core.IntKind.bounds 14769557542867983223

MojoGrimoire.Core.IntBounds.fits 15832075025491128436

MojoGrimoire.Core.IntBounds.position 14101872852544671840
```
