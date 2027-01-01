import VersoManual
import MojoGrimoire.Check.VectorCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operations on vectors" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.binaryNamed? MojoGrimoire.Check.unaryNamed? MojoGrimoire.Check.maskMethods MojoGrimoire.Check.reductions
*Definition: the operators in the operations.* The operators act on vectors by
their methods. The methods `eq`, `ne`, `lt`, `le`, `gt` and `ge` compare lane by
lane. The reductions `reduce_add`, `reduce_mul`, `reduce_and` and `reduce_or`
combine lanes by `+`, `*`, `&` and `|`.
:::

:::readable MojoGrimoire.Core.VectorCall.types MojoGrimoire.Check.vectorSig
*Rule: the types of an operation.* Let $`v` be the type of the vector that an
operation is called on.

- An operator that computes takes two vectors of the type $`v` and gives one.
  The exponent of `**` may have another number type.
- The operators `==` and `!=` give one $`\mathsf{Bool}`, and the comparing
  methods a mask.
- A lane is read at an $`\mathsf{Int}`, and a value stored in one has the type
  of the lanes.
- A reduction gives a number, or a vector with as many lanes as it leaves. The
  number of bits that are set is an $`\mathsf{Int}`.
- `select` on a mask takes two vectors of one type with as many lanes, and
  gives one.
- `join` and `interleave` give a vector with twice as many lanes. `split` and
  `deinterleave` give a tuple of two with half as many, and `divmod` a tuple of
  the quotients and the remainders. When the number is not known, the result has
  the one that stands for twice or half of it.
- `min`, `max`, `clamp` and `fma` take vectors of the type $`v` and give one.
- `as_bytes` gives an array of $`\mathsf{UInt8}`, as long as $`v` has bytes, and
  `from_bytes` takes such an array and gives a vector of the type $`v`.
- A function of numbers that is not defined on the type of the lanes takes and
  gives what the table of these functions says.

An argument of another type is a type mismatch.
:::

:::readable MojoGrimoire.Check.vectorIndexError MojoGrimoire.Check.constantVectorIndex MojoGrimoire.Check.filledConstant
*Rule: a vector is no index.* `v.__mlir_index__()` of a vector $`v` of several lanes is `violatedConstraint`, found at
instantiation. When $`v` is a constant and its lanes are of the type `Int`, the error is `typeMismatch`. A constant is
here a name of one, `SIMD[DType.int, 2](1)` with one number that is written for every lane, or what an operator
gives of these. A division, `//`, `%` and `**` give no constant.
:::

:::readable MojoGrimoire.Core.VectorCall.holds MojoGrimoire.Check.vectorFault
*Rule: the constraints of an operation.* Each is `violatedConstraint` when it
does not hold, found at instantiation, after every error in the types. None
fails for a number that is not known yet.

- Every type of vector has a number of lanes that is allowed.
- The type of the lanes has the operator, or the one that a reduction applies.
  `reduce_and`, `reduce_or` and `reduce_bit_count` need integers or boolean
  scalars, `is_power_of_two` integers, and `fma` and `divmod` no boolean
  scalars.
- `<`, `<=`, `>` and `>=` compare numbers alone, not vectors of several lanes.
  `min` and `max` of any other number of vectors than two compare so.
- A list literal has as many elements as the vector has lanes. When it does not,
  the error is `noMatchingInit`.
- A variant is only given, and only asked for, a type that it has.
- The exponent of `**` is a vector of the type of the base, or one integer.
- The lanes convert to the type that `cast` or a construction gives them.
- A $`\mathsf{Bool}` does not become every lane of a vector, unless the
  argument is named `fill`, and a floating-point literal is no lane of integers
  or of boolean scalars. A type that takes one number takes no vector.
- `select` is called on a mask.
- The lanes that `slice` takes and `insert` replaces lie in the vector, and the
  offset of `insert` is a multiple of the number of lanes that it puts there.
- `rotate_left` by $`k` needs $`-n \le k < n`, and `shift_left` needs
  $`0 \le k \le n`. So do the same methods to the right.
- `shuffle` picks $`n` lanes, each with an index from 0 to $`2n - 1`.
- `split` and `deinterleave` need two lanes or more.
- `bitcast` keeps the number of bits, and neither side has boolean scalars.
- `pack_bits` gives unsigned integers with one bit for each lane.
- `from_bytes` takes as many bytes as the type has. The order with the greatest byte
  first is for integers alone, in both directions.
- A function of numbers is defined on the type of the lanes.
:::

```pins
MojoGrimoire.Check.binaryNamed? 13188964782476400599

MojoGrimoire.Check.unaryNamed? 13184297327626779502

MojoGrimoire.Check.maskMethods 1760574319312090387

MojoGrimoire.Check.reductions 14272022073462347570

MojoGrimoire.Core.VectorCall.types 14012888346715126495

MojoGrimoire.Check.vectorSig 7936694817901754369

MojoGrimoire.Core.VectorCall.holds 2511906377086679752

MojoGrimoire.Check.vectorFault 16179388493571560104

MojoGrimoire.Check.vectorIndexError 15954961865279144160

MojoGrimoire.Check.constantVectorIndex 16956522418989575954

MojoGrimoire.Check.filledConstant 6616136952952503062
```
