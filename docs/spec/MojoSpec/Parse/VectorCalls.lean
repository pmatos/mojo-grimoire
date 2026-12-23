import VersoManual
import MojoGrimoire.Parse.VectorCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions with vectors" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Operand MojoGrimoire.Parse.lanesOf MojoGrimoire.Parse.asVector MojoGrimoire.Parse.vectorOperator MojoGrimoire.Parse.vectorUnary
*Rule: operators on vectors.* When one operand of an operator is a vector, the
other becomes one of its type if it can. The exponent of `**` may stay a number
or a vector of another type, which a constraint then judges, and so may the base
of a vector. $`\mathsf{and}` and $`\mathsf{or}` give one of two vectors.
:::

:::readable MojoGrimoire.Parse.vectorOf MojoGrimoire.Parse.vectorFilled MojoGrimoire.Parse.vectorToNumber
*Rule: constructions.* $`\mathsf{SIMD}[t, n](\dots)` takes

- nothing, for zeros;
- one number of any type, which is converted to $`t` as $`t(x)` does and fills
  every lane;
- one vector of $`n` lanes, each of which is converted so;
- $`n` values, each a literal or a number of the type $`t`;
- a $`\mathsf{Bool}` or a boolean scalar with the name `fill`, for a mask.

Any other arguments are `noMatchingInit`. The meaning of a construction with
fewer or more values than lanes is not fixed. `v.cast[DType.t]()` converts each
lane.
:::

:::readable MojoGrimoire.Parse.LaneArg MojoGrimoire.Parse.laneArg? MojoGrimoire.Parse.laneArgs? MojoGrimoire.Parse.laneArgAt MojoGrimoire.Parse.laneNumber MojoGrimoire.Parse.laneType
*Definition: arguments in brackets.* An argument in the brackets of a method or
a function on vectors is an integer or a member of `DType`, which may be written
with a dot alone, `.int8`. It stands for the parameter at its position, or for
the one that it names.
:::

:::readable MojoGrimoire.Parse.vectorMethod MojoGrimoire.Parse.vectorMethod.call? MojoGrimoire.Parse.vectorMethod.lanePicks
*Rule: methods of vectors.* A number has the methods of a vector of one lane.
An argument of a method becomes a vector as the operand of an operator does. A
literal that `insert` puts in a vector stays a literal. A method without an
argument that it needs is `arityMismatch`.
:::

:::readable MojoGrimoire.Parse.vectorFunction
*Rule: functions of the prelude on vectors.* `min`, `max`, `abs`, `round`,
`divmod`, `pow`, `any` and `all` take a vector as their first argument. The
second argument of `min` and `max` becomes a vector of the type of the first,
or the call is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.bitsFunction MojoGrimoire.Parse.vectorByName
*Rule: `bitcast` and `pack_bits`.* Both are functions of `std.memory`.
`bitcast[DType.t, n](v)` has as many lanes as $`v` unless $`n` says otherwise.
`pack_bits[DType.t, n](m)` has one lane unless $`n` says otherwise, and without
brackets it gives the unsigned integer with as many bits as $`m` has lanes. An
argument that is no vector is a type mismatch, as is one with other lanes than
boolean scalars for `pack_bits`.
:::

```pins
```
