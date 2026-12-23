import VersoManual
import MojoGrimoire.Core.Vector
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Vectors of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.VectorTy MojoGrimoire.Core.VectorTy.name MojoGrimoire.Core.VectorTy.ofName? MojoGrimoire.Core.isVectorName MojoGrimoire.Core.VectorTy.ty MojoGrimoire.Core.Ty.vector? MojoGrimoire.Core.Ty.lanes? MojoGrimoire.Core.VectorTy.mask MojoGrimoire.Core.lanesField
*Definition: the types of vectors.* A vector type is $`\mathsf{SIMD}[t, n]`: the
type $`t` of its lanes, a number type, and their number $`n`. With one lane it
is $`t` itself. The mask of a vector type has a boolean scalar for each lane.
:::

:::readable MojoGrimoire.Core.VectorTy.wellFormed
*Rule: the number of lanes.* It is a power of two, at most 32768.
:::

:::readable MojoGrimoire.Core.VectorCall MojoGrimoire.Core.VectorCall.name MojoGrimoire.Core.VectorCall.ofName? MojoGrimoire.Core.vectorPrefix MojoGrimoire.Core.vectorOutside MojoGrimoire.Core.fillCallee
*Definition: an operation on vectors.* It is named by a method or a function,
the numbers in its brackets, the type of the vector it is called on, and one
more type of vector: that of its result, or of its other operand. The operator
`+` on vectors, for example, is the operation `__add__`, and
`v.slice[2, offset=1]()` is `slice` with the number 1 and a result of two
lanes. An operation whose result nothing fixes has no meaning here.
:::

:::readable MojoGrimoire.Core.vectorMethods MojoGrimoire.Core.vectorParameters MojoGrimoire.Core.reductionNames MojoGrimoire.Core.isVectorMethod
*Definition: the methods of vectors.* These are the methods that a vector has
beside those of the operators. Many take a value or more in brackets: the
target of `cast`, an offset, the lanes that `shuffle` picks, or the number of
lanes that a reduction leaves.
:::

:::readable MojoGrimoire.Core.pickLanes MojoGrimoire.Core.turnLanes MojoGrimoire.Core.moveLanes MojoGrimoire.Core.interleaveLanes MojoGrimoire.Core.deinterleaveLanes MojoGrimoire.Core.putLanes
*Definition: moving lanes.* Let $`x` have the lanes $`x_0, \dots, x_{n-1}`.

- `shuffle` picks the lanes with the indices in its brackets. With a second
  vector the lanes of that one follow those of $`x`. Without it an index
  $`i \ge n` picks $`x_{i - n}`.
- `rotate_left` by $`k` gives $`x_k, \dots, x_{n-1}, x_0, \dots, x_{k-1}`, and
  a negative $`k` turns the other way.
- `shift_left` by $`k` gives $`x_k, \dots, x_{n-1}` and $`k` zeros.
- `interleave` takes the lanes of two vectors in turn: $`x_0, y_0, x_1, y_1`.
  `deinterleave` gives the lanes with an even index and those with an odd one.
- `insert` puts the lanes of a smaller vector in the place of those from an
  offset on.
:::

:::readable MojoGrimoire.Core.halveLanes MojoGrimoire.Core.reduceLanes
*Definition: reductions.* One step combines the lane $`x_i` with the lane
$`x_{i + n/2}`, for each $`i < n/2`, and leaves half of the lanes. The steps
go on until as many lanes are left as the reduction gives, one unless its
brackets say more. The sum of four lanes is
$`(x_0 + x_2) + (x_1 + x_3)`, and for floating-point numbers, each of whose
sums is rounded, the order shows in the result.
:::

:::readable MojoGrimoire.Core.NumTy.bits? MojoGrimoire.Core.Number.toBits? MojoGrimoire.Core.Number.ofBits? MojoGrimoire.Core.recastBits?
*Definition: the bits of a vector.* They are those of its lanes, those of the
lane 0 lowest. The same bits read as lanes of another type and number, of the
same total width, are the value of `bitcast` and of `to_bits`. The bits of
boolean scalars and of the four-bit format are not described here.
:::

:::readable MojoGrimoire.Core.packTruths MojoGrimoire.Core.unsignedOf?
*Definition: the bits of a mask.* `pack_bits` gives the number whose bit $`i` is
set when the lane $`i` of a vector of boolean scalars is true.
:::

```pins
```
