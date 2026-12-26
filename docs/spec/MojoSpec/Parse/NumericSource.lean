import VersoManual
import MojoGrimoire.Parse.NumericSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Limits and parts of numbers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.finiteLimitSource MojoGrimoire.Parse.limitSource MojoGrimoire.Parse.nanSource MojoGrimoire.Parse.numericSources
*Rule: the limits of a type of numbers.* The functions of `std.utils.numerics`
take a `DType` $`d` in brackets, which is a constant or a parameter:

- `max_finite[d]()` and `min_finite[d]()` are the greatest and the least finite
  number of the type, and `True` and `False` for `DType.bool`;
- `max_or_inf[d]()` and `min_or_neg_inf[d]()` are the greatest and the least
  value of the type, an infinity for a type of floating-point numbers;
- `inf[d]()`, `neg_inf[d]()` and `nan[d]()` are the values of those names, and a
  `violatedConstraint` for another type.
:::

:::readable MojoGrimoire.Parse.accumulationSource
*Rule: `get_accum_type`.* `get_accum_type[d]()` is the type in which numbers of
the type $`d` are added up: `float32`, or the `preferred_accum_type` in the
brackets, for the two formats of 16 bits, and $`d` itself for any other type.
:::

:::readable MojoGrimoire.Parse.floatPartsSource
*Rule: `FPUtils`.* The static methods of `FPUtils[d]` give the parts of a
floating-point number of the type $`d` as its bits hold them, each an `Int`.
`mantissa_width()` and `exponent_width()` count the bits of the fraction and of
the exponent, and the masks pick a part. For a value, `get_exponent_biased(x)`,
`get_mantissa(x)` and `get_sign(x)` are the parts themselves, and the exponent is
stored: `exponent_bias()` more than the power of two. `bitcast_to_integer(x)` reads the
bits as a signed integer of their width, so for a negative number all higher bits
of the `Int` are set. `get_exponent(x)` leaves these in place: for a negative number
that is shorter than 64 bits it is negative too. The formats of 8 bits, and the
mask of a NaN that signals nothing, have no meaning here.
:::

:::readable MojoGrimoire.Parse.endianSource
*Rule: `Endian`.* It is an `enum` with the cases `big` and `little`, the order of the
bytes of a number from the greatest and from the least. `Endian.native()` is
`little`.
:::

```pins
MojoGrimoire.Parse.finiteLimitSource 2904536429501409697

MojoGrimoire.Parse.limitSource 9986377988965593059

MojoGrimoire.Parse.nanSource 14062729434188212381

MojoGrimoire.Parse.numericSources 13772277186450150770

MojoGrimoire.Parse.accumulationSource 17715924292038597468

MojoGrimoire.Parse.floatPartsSource 3837029378015118581

MojoGrimoire.Parse.endianSource 18426226674807676468
```
