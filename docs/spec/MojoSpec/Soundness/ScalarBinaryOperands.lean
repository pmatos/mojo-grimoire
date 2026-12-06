import VersoManual
import MojoGrimoire.Soundness.ScalarBinaryOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binary operands and delayed variable reads" =>

:::moduleDocs (fingerprint := "759692727048192968")
:::

A binary operator may read a variable’s value after its other operand has been evaluated. The variable must still be readable at that point.

:::readable MojoGrimoire.Soundness.ScalarCheck.recheckBoth MojoGrimoire.Soundness.ScalarCheck.recheckNoLiterals (fingerprint := "11945751800713668950")
A delayed variable read refers to the same location, and no change recorded in between, at whatever positions the operands were validated, invalidates a whole variable. Scalar operands contain no list or array literal elements to read again.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.binaryTyOfMethod MojoGrimoire.Soundness.ScalarCheck.scalarCheckedBinary (fingerprint := "16583744349788567477")
If the operands satisfy a built-in binary operator’s requirements, a valid expression has the result type of that operator. Logical operators can also be subject to restrictions on constant tests, and other operators can require delayed variable reads.
:::
