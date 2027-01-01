import VersoManual
import MojoGrimoire.Core.Vector
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Vectors of numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.VectorTy MojoGrimoire.Core.VectorTy.name MojoGrimoire.Core.VectorTy.ofName? MojoGrimoire.Core.VectorTy.key MojoGrimoire.Core.VectorTy.ofKey? MojoGrimoire.Core.isVectorName MojoGrimoire.Core.VectorTy.ty MojoGrimoire.Core.Ty.vector? MojoGrimoire.Core.Ty.lanes? MojoGrimoire.Core.VectorTy.mask MojoGrimoire.Core.lanesField
*Definition: the types of vectors.* A vector type is $`\mathsf{SIMD}[t, n]`: the
type $`t` of its lanes, a number type, and their number $`n`. With one lane it
is $`t` itself. The mask of a vector type has a boolean scalar for each lane.
:::

:::readable MojoGrimoire.Core.VectorTy.wellFormed
*Rule: the number of lanes.* It is a power of two, at most 32768.
:::

:::readable MojoGrimoire.Core.unknownLength MojoGrimoire.Core.VectorTy.isOpen MojoGrimoire.Core.VectorCall.isOpen
*Definition: an unknown number of lanes.* Where a declaration is checked for all
values of its parameters, a number that no vector has stands for each number
of lanes, or number in brackets, that is not known.
:::

:::readable MojoGrimoire.Core.negativeLength MojoGrimoire.Core.lengthOf MojoGrimoire.Core.writtenLength
*Definition: a number below zero in a type.* A program may write `BitSet[-1]` or
`Array[Int, -1]`. For such a number $`k` the type holds $`2 \cdot 10^{15} + |k|`,
which no other type holds, and a program that asks for the number gets $`k`.
:::

:::readable MojoGrimoire.Core.VectorCall MojoGrimoire.Core.VectorCall.name MojoGrimoire.Core.VectorCall.ofName? MojoGrimoire.Core.vectorPrefix MojoGrimoire.Core.vectorOutside MojoGrimoire.Core.fillCallee MojoGrimoire.Core.anyLengthPrefix MojoGrimoire.Core.castPrefix MojoGrimoire.Core.anyLengthOf?
*Definition: an operation on vectors.* It is named by a method or a function,
the numbers in its brackets, the type of the vector it is called on, and one
more type of vector: that of its result, or of its other operand. The operator
`+` on vectors, for example, is the operation `__add__`, and
`v.slice[2, offset=1]()` is `slice` with the number 1 and a result of two
lanes. An operation whose result nothing fixes has no meaning here. The
constructions `SIMD[t, n](fill=b)` and `SIMD[t](x)` have names of their own.
So has `x.cast[t]()`, which is `SIMD[t](x)` for a number or a vector $`x`.
:::

:::readable MojoGrimoire.Core.vectorMethods MojoGrimoire.Core.vectorParameters MojoGrimoire.Core.reductionNames MojoGrimoire.Core.isVectorMethod
*Definition: the methods of vectors.* These are the methods that a vector has
beside those of the operators. Many take a value or more in brackets: the
target of `cast`, an offset, the lanes that `shuffle` picks, or the number of
lanes that a reduction leaves.
:::

:::readable MojoGrimoire.Core.laneMoves MojoGrimoire.Core.laneMoveName MojoGrimoire.Core.laneMove? MojoGrimoire.Core.takesLanes
*Definition: vectors in memory.* A pointer to a number reads and writes a vector
with `unsafe_load` and `unsafe_store`: its lanes are numbers one after the other
in memory. The brackets after the name hold the number of lanes, one unless
they say more.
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

:::readable MojoGrimoire.Core.VectorTy.bytes? MojoGrimoire.Core.laneBytes? MojoGrimoire.Core.lanesOfBytes?
*Definition: the bytes of a vector.* They are those of its lanes, those of the lane
0 first. In each lane the least byte comes first, or the greatest one if the order
$`\mathsf{big}` is asked for:
$$`\mathsf{Int32}(1) \mapsto [1, 0, 0, 0] \qquad \mathsf{Int32}(1) \mapsto_{\mathsf{big}} [0, 0, 0, 1]`
:::

:::readable MojoGrimoire.Core.packTruths MojoGrimoire.Core.unsignedOf?
*Definition: the bits of a mask.* `pack_bits` gives the number whose bit $`i` is
set when the lane $`i` of a vector of boolean scalars is true.
:::

```pins
MojoGrimoire.Core.laneMoves 6741491516825519088

MojoGrimoire.Core.laneMoveName 6020944394082376548

MojoGrimoire.Core.laneMove? 7068434506321215314

MojoGrimoire.Core.takesLanes 12419150643993993474

MojoGrimoire.Core.VectorTy 17078541942651140933

MojoGrimoire.Core.VectorTy.name 1319466975291030218

MojoGrimoire.Core.VectorTy.ofName? 14081099541073890576

MojoGrimoire.Core.isVectorName 10660575596503050252

MojoGrimoire.Core.VectorTy.ty 8142968632765045501

MojoGrimoire.Core.Ty.vector? 8800930800272697777

MojoGrimoire.Core.Ty.lanes? 10821185420449830507

MojoGrimoire.Core.VectorTy.mask 985038913936402753

MojoGrimoire.Core.lanesField 786735669838998786

MojoGrimoire.Core.VectorTy.wellFormed 6736984695635068125

MojoGrimoire.Core.VectorCall 15244685452593075844

MojoGrimoire.Core.VectorCall.name 8233209493429400725

MojoGrimoire.Core.VectorCall.ofName? 14360582415925882029

MojoGrimoire.Core.vectorPrefix 5707746673846073662

MojoGrimoire.Core.vectorOutside 14061019222157286208

MojoGrimoire.Core.fillCallee 10044994884511140556

MojoGrimoire.Core.vectorMethods 3763437115776667315

MojoGrimoire.Core.vectorParameters 3359843064741053203

MojoGrimoire.Core.reductionNames 18063905647975317700

MojoGrimoire.Core.isVectorMethod 8914384791772405639

MojoGrimoire.Core.pickLanes 1450111123837034341

MojoGrimoire.Core.turnLanes 18081432226820453622

MojoGrimoire.Core.moveLanes 9284409418414923366

MojoGrimoire.Core.interleaveLanes 16639839587273153994

MojoGrimoire.Core.deinterleaveLanes 11959288884588961392

MojoGrimoire.Core.putLanes 10008381689953931151

MojoGrimoire.Core.halveLanes 13105078645403120058

MojoGrimoire.Core.reduceLanes 1318118024263775621

MojoGrimoire.Core.NumTy.bits? 17841775719716082065

MojoGrimoire.Core.Number.toBits? 10536137123076197341

MojoGrimoire.Core.Number.ofBits? 10729932364884984473

MojoGrimoire.Core.recastBits? 12692599333233102286

MojoGrimoire.Core.packTruths 12921232905115282684

MojoGrimoire.Core.unsignedOf? 10746773375968682551

MojoGrimoire.Core.unknownLength 6774751688796258908

MojoGrimoire.Core.VectorTy.isOpen 12514193540127117086

MojoGrimoire.Core.VectorCall.isOpen 6378823081204499940

MojoGrimoire.Core.VectorTy.key 3712955121025653120

MojoGrimoire.Core.VectorTy.ofKey? 11478109979262480040

MojoGrimoire.Core.VectorTy.bytes? 13482719854452203842

MojoGrimoire.Core.laneBytes? 15259960146976809024

MojoGrimoire.Core.lanesOfBytes? 13930212461955780014

MojoGrimoire.Core.anyLengthPrefix 765564932016897120

MojoGrimoire.Core.anyLengthOf? 14853959069436910511

MojoGrimoire.Core.negativeLength 333630315111102109

MojoGrimoire.Core.lengthOf 2581543205388274820

MojoGrimoire.Core.writtenLength 604840080927864587

MojoGrimoire.Core.castPrefix 2244687965240883767
```
