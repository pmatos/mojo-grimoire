import VersoManual
import MojoGrimoire.Interp.Slices
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Strided slices of a list" =>

:::moduleDocs
:::

A strided slice of a list is a new list. It holds copies of the elements
at the positions that the slice takes, in order. It is independent of the
list that it is taken from. A contiguous slice gives a view into the list
instead.

:::readable MojoGrimoire.Interp.sliceBound
*Definition: a bound of a slice.* For a list of $`n` elements and a step
$`c`, a negative bound $`s` counts from the end of the list, and gives
$`s + n` when that is not negative. A bound outside the list moves to the
end of the list at which the direction of the step stops: below the list
it gives $`0` when $`0 < c`, and $`-1` otherwise; at or past $`n` it gives
$`n` when $`0 < c`, and $`n - 1` otherwise.
:::

:::readable MojoGrimoire.Interp.slicePositions
*Definition: the positions of a slice.* An omitted start is $`0` when the
step is positive, and $`n - 1` otherwise. An omitted end is $`n` when the
step is positive, and $`-1` otherwise. A written bound is adjusted as
above. The positions are the elements of the integer range with these
bounds and this step, in order.
:::

:::readable MojoGrimoire.Interp.sliceValues
*Definition: the values of the parts.* A part that is not written, or
whose value is `None` or an empty optional value, is omitted. Every other
part is an $`\mathsf{Int}`, or an optional value that holds one.
:::

:::readable MojoGrimoire.Interp.stridedSlice
*Definition: a strided slice.* The slice reads the length of the list
after its parts are evaluated. An omitted step is $`1`. It gives the list of copies of the elements
at the positions of the slice, made in that order.
:::

```pins
MojoGrimoire.Interp.sliceBound 13172907870239869544

MojoGrimoire.Interp.slicePositions 1827710512065184075

MojoGrimoire.Interp.sliceValues 10063095194142246973

MojoGrimoire.Interp.stridedSlice 15506586959964876248

```
