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
of a vector. $`\mathsf{and}` and $`\mathsf{or}` give one of two vectors. No
vector has the operator `@`.
:::

:::readable MojoGrimoire.Parse.vectorOf MojoGrimoire.Parse.firstLanes MojoGrimoire.Parse.vectorFilled MojoGrimoire.Parse.vectorToNumber MojoGrimoire.Parse.scalarOf MojoGrimoire.Parse.vectorOfAny
*Rule: constructions.* $`\mathsf{SIMD}[t, n](\dots)` takes

- nothing, for zeros;
- one number of any type, which is converted to $`t` as $`t(x)` does and fills
  every lane;
- one vector of $`n` lanes, each of which is converted so;
- $`n` values or more, each a literal or a number of the type $`t`: all are
  evaluated, and the first $`n` fill the lanes;
- a $`\mathsf{Bool}` or a boolean scalar with the name `fill`, for a mask.

Any other arguments are `noMatchingInit`. The meaning of a construction with
fewer values than lanes is not fixed. Where the number of lanes is not
known yet, any number of values fits.

$`\mathsf{Scalar}(x)`, without a type, is $`x`, a number or a $`\mathsf{Bool}`. A text
fits several constructors, `ambiguousCall`, and anything else none.

$`\mathsf{SIMD}[t](x)`, without a number of lanes, takes that of its argument: a
vector gives one of the same length, each lane converted, as `x.cast[t]()` does, and a
number gives a number. A literal of a fraction is a $`\mathsf{Float64}` first, so
`SIMD[DType.int8](1.5)` is 1. Any other arguments than one number or one vector
are `noMatchingInit`, and a $`\mathsf{Bool}` for a boolean scalar is
`violatedConstraint`. So is a vector of several lanes for a type that takes one
number, as in $`\mathsf{Int8}(v)`. Only a number and a vector have `cast`: for any other value, a
$`\mathsf{Bool}` and a literal of a fraction among them, `x.cast[t]()` is `unknownAttribute`.
:::

:::readable MojoGrimoire.Parse.vectorMethod MojoGrimoire.Parse.vectorMethod.call? MojoGrimoire.Parse.vectorMethod.lanePicks
*Rule: methods of vectors.* A number has the methods of a vector of one lane.
An argument of a method becomes a vector as the operand of an operator does. A
literal that `insert` puts in a vector stays a literal. A method without an
argument that it needs is `arityMismatch`.
:::

:::readable MojoGrimoire.Parse.pointerHelper MojoGrimoire.Parse.pointerLanes
*Rule: vectors in memory.* For a pointer `p` to a number,
`p.unsafe_load[width=4]()` reads a vector of four lanes and
`p.unsafe_store[width=4](v)` writes one. The width may be a parameter in brackets. A store takes the width from its value
when it is not given, and one number fills all the lanes. With two
arguments, or one for a load, the first is an offset, as for `unsafe_offset`.
An `alignment`, `volatile`, `invariant` and `non_temporal` change nothing. A pointer to
anything else than a number, even to a `Bool`, has neither method, and a value of another width or type does not fit:
`noMatchingMethod`.

The other methods of a pointer to a $`T` that stand for calls (`pointerHelper`) are these:

- `p.write(v)` stores $`v`, for a $`T` with trivial destruction, `violatedConstraint`
  otherwise;
- `p.unsafe_write(copy=x)` stores a copy of $`x`, and `p.unsafe_write(init_with=f)` what
  `f()` gives. The call reads $`x` and changes the target of `p`, so it is `argumentExclusivity`
  when `p` may point to $`x`, and `noMatchingMethod` when $`T` cannot be copied;
- `p.unsafe_write_move_from(q)` moves the value of $`q` to $`p`, and
  `p.swap_pointees(q)` exchanges the two;
- `p.unsafe_deinit_pointee_with(f)` gives the value to `f`, with no move.
:::

:::readable MojoGrimoire.Parse.vectorFunction
*Rule: functions of the prelude on vectors.* `len` gives the number of lanes.
`min`, `max`, `abs`, `round` to a whole number, `divmod`, `pow`, `any` and `all` take a vector as
their first argument. The other arguments of `min` and `max` become vectors of the
type of the first, or the call is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.bitsFunction
*Rule: `bitcast` and `pack_bits`.* Both are functions of `std.memory`, and only
a program that imports one has it.
`bitcast[DType.t, n](v)` has as many lanes as $`v` unless $`n` says otherwise.
`pack_bits[DType.t, n](m)` has one lane unless $`n` says otherwise, and without
brackets it gives the unsigned integer with as many bits as $`m` has lanes. An
argument that is no vector is a type mismatch, as is one with other lanes than
boolean scalars for `pack_bits`.
:::

:::readable MojoGrimoire.Parse.vectorConversion
*Rule: the calls that are operations on vectors.* They are the constructions
of a vector or of a number from several values, a function of the prelude whose first argument is one, and `bitcast`
and `pack_bits`. `SIMD` without brackets is `noMatchingInit`. A function that
the program declares hides the one of its name.
:::

```pins
MojoGrimoire.Parse.pointerLanes 158375545881703921

MojoGrimoire.Parse.Operand 3802302213847027960

MojoGrimoire.Parse.lanesOf 15318466891468980250

MojoGrimoire.Parse.asVector 9545010706799108230

MojoGrimoire.Parse.vectorOperator 464445112261099149

MojoGrimoire.Parse.vectorUnary 2119671600382334959

MojoGrimoire.Parse.vectorOf 11620687950890342291

MojoGrimoire.Parse.vectorFilled 18405125786587401016

MojoGrimoire.Parse.vectorToNumber 16043030201506442047

MojoGrimoire.Parse.vectorMethod 16316283121121156946

MojoGrimoire.Parse.vectorMethod.call? 14857976410310274322

MojoGrimoire.Parse.vectorMethod.lanePicks 13426964081449508126

MojoGrimoire.Parse.vectorFunction 1910759371439682396

MojoGrimoire.Parse.bitsFunction 3060602259539412351

MojoGrimoire.Parse.vectorConversion 1962082086624443845

MojoGrimoire.Parse.pointerHelper 2097644918461402570
MojoGrimoire.Parse.firstLanes 13732286784156534265
MojoGrimoire.Parse.scalarOf 6198561887716569813
MojoGrimoire.Parse.vectorOfAny 17287802359422067792
```
