import VersoManual
import MojoGrimoire.Core.TextPieces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The pieces of a number" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.digitPieces MojoGrimoire.Core.exponentPieces MojoGrimoire.Core.unsignedFloatPieces MojoGrimoire.Core.numberPieces
*Definition: the pieces of a number.* A number below zero starts with the piece
`-`. An integer goes on with an empty piece and its digits, so `-12` is `-`,
an empty piece and `12`. A floating-point number has an empty piece before each
of its digits, but for the zeros that only fill a place:

- one that is written with an exponent has its digits, with `.` after the first
  if there are more, then `e+` or `e-`, a `0` if a negative exponent has one
  digit, and the digits of the exponent;
- a whole one has its digits up to the last that is not zero, a `0` for each
  zero after it, and `.0`;
- one from 1 up has the digits before the point, `.` and those after it;
- one below 1 has `0` and `.`, or, when a zero follows the point, `0.` and a `0`
  for each such zero, and then its digits.

So `120.0` is an empty piece, `1`, an empty piece, `2`, `0` and `.0`. Zero,
`0.0`, an infinity, what is no number, and a truth value are one piece each.
:::

```pins
MojoGrimoire.Core.digitPieces 8492297391088694292

MojoGrimoire.Core.exponentPieces 16766176908907176897

MojoGrimoire.Core.unsignedFloatPieces 17083728491671156051

MojoGrimoire.Core.numberPieces 12354012971241913083
```
