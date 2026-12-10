import VersoManual
import MojoGrimoire.Soundness.ScalarBinaryOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binary operands and delayed variable reads" =>

:::moduleDocs
:::

A binary operator may read a variable’s value after its other operand has been evaluated. The variable must still be readable at that point. So must a field of a struct parameter read so.

:::readable MojoGrimoire.Soundness.ScalarCheck.recheckBoth MojoGrimoire.Soundness.ScalarCheck.recheckNoLiterals
Validating again the variables, fields and list elements that the operands of the fragment are read from, at whatever positions the operands were validated, changes nothing. The operands contain no list or array literal elements to read again.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.binaryTyOfMethod MojoGrimoire.Soundness.ScalarCheck.scalarCheckedBinary
If the operands satisfy a built-in binary operator’s requirements, a valid expression has the result type of that operator. Logical operators can also be subject to restrictions on constant tests, and other operators can require delayed variable reads.
:::

```pins
MojoGrimoire.Soundness.ScalarCheck.recheckBoth 1055251709717279593

MojoGrimoire.Soundness.ScalarCheck.recheckNoLiterals 15136969299027943768

MojoGrimoire.Soundness.ScalarCheck.binaryTyOfMethod 13741320596478690668

MojoGrimoire.Soundness.ScalarCheck.scalarCheckedBinary 1905784716230033576
```
