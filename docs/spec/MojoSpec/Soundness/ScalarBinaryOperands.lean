import VersoManual
import MojoGrimoire.Soundness.ScalarBinaryOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binary operands and delayed variable reads" =>

:::moduleDocs (fingerprint := "1781385312870875400")
:::

A binary operator may read a variable’s value after its other operand has been evaluated. The variable must still be readable at that point. So must a field of a struct parameter read so.

:::readable MojoGrimoire.Soundness.ScalarCheck.recheckBoth MojoGrimoire.Soundness.ScalarCheck.recheckNoLiterals (fingerprint := "6466316300221934134")
Validating again the variables and fields that the operands of the fragment are read from, at whatever positions the operands were validated, changes nothing. The operands contain no list or array literal elements to read again.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.binaryTyOfMethod MojoGrimoire.Soundness.ScalarCheck.scalarCheckedBinary (fingerprint := "15904898251408863093")
If the operands satisfy a built-in binary operator’s requirements, a valid expression has the result type of that operator. Logical operators can also be subject to restrictions on constant tests, and other operators can require delayed variable reads.
:::
