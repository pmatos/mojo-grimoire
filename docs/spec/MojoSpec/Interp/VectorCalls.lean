import VersoManual
import MojoGrimoire.Interp.VectorCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the operations on vectors give" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.Value.lanes? MojoGrimoire.Interp.Value.ofLanes MojoGrimoire.Interp.laneTruth MojoGrimoire.Interp.laneHolds
*Definition: the value of a vector.* It is the sequence of its lanes. A lane is
true when it is not zero.
:::

:::readable MojoGrimoire.Interp.chosenLane MojoGrimoire.Interp.wholeLane MojoGrimoire.Interp.absoluteLane MojoGrimoire.Interp.fusedLane MojoGrimoire.Interp.bitCount MojoGrimoire.Interp.isPowerOfTwo
*Definition: functions of lanes.* `min` and `max` give the lesser and the
greater of two lanes, and the number when the other lane is a NaN. The
magnitude of the least integer of a signed type is that integer. `fma` gives
$`x \cdot y + z`, rounded once for floating-point lanes. Zero is no power of
two.
:::

:::readable MojoGrimoire.Interp.recastLanes MojoGrimoire.Interp.lanesText
*Definition: bits and texts.* `bitcast` reads the bits of all lanes again as
those of another type. The text of a vector is `[1, 2]`, and its representation
the name of its type with the lanes in parentheses.
:::

:::readable MojoGrimoire.Interp.laneIndex
*Rule: the index of a lane.* It counts from 0. An index that is negative, or
not less than the number of lanes, is checked by nothing in Mojo. What such a
program does is not fixed, and it has no meaning here.
:::

:::readable MojoGrimoire.Interp.laneResult MojoGrimoire.Interp.pairResult? MojoGrimoire.Interp.vectorResult
*Rule: the result of an operation.* An operator, a comparing method, `min`,
`max`, `clamp`, `fma` and `divmod` give in each lane what they give for the
numbers in that lane of their arguments. An operation that has no meaning for
one of them, such as a division by the integer zero, has none for the vectors.

- `==` on vectors holds when it holds in every lane, and `!=` when it holds in
  some.
- `clamp` of $`x` between $`a` and $`b` is $`\max(\min(x, b), a)`.
- `select` gives the lane of its first argument where the mask is true, and
  that of the second elsewhere.
- `any` holds when some lane is not zero, and `all` when none is.
- `in` looks for a lane equal to a number.
:::

```pins
```
