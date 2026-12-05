import VersoManual
import MojoGrimoire.Soundness.ScalarBinaryOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Binary operands and delayed variable reads" =>

:::moduleDocs (fingerprint := "4409141802231331895")
:::

A binary operator may read a variable’s value after its other operand has been evaluated. The variable must still be readable at that point.

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableRead MojoGrimoire.Soundness.ScalarCheck.scalarPlaces MojoGrimoire.Soundness.ScalarCheck.scalarLateLocs (fingerprint := "3656916182526042011")
Passing a scalar variable by reference reads its location. A bare variable supplies the only location whose read can be delayed in a scalar expression. A compound scalar operand supplies a value.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.markReads MojoGrimoire.Soundness.ScalarCheck.unchangedAtMark (fingerprint := "9692278121071330475")
The position of a read in the history of writes determines which later changes matter. If that position is still the end of the history, no write intervened.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.expectInt MojoGrimoire.Soundness.ScalarCheck.resultCopyReads MojoGrimoire.Soundness.ScalarCheck.scalarIntArgument (fingerprint := "14497129876590233369")
A non-logical operator overloaded on an integer literal takes its right operand as a read argument of type Int. A variable supplies its location. A compound scalar expression, a call with no arguments included, supplies its Int value and returns no reference. Retaining that operand until the operation preserves its type.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.recheckOne MojoGrimoire.Soundness.ScalarCheck.recheckBoth MojoGrimoire.Soundness.ScalarCheck.scalarLiteralLocs MojoGrimoire.Soundness.ScalarCheck.recheckNoLiterals (fingerprint := "17351722036450074725")
When neither scalar operand changes a binding, a delayed variable read refers to the same location and encounters no intervening write. Scalar operands contain no list or array literal elements to read again.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.binaryTyOfMethod MojoGrimoire.Soundness.ScalarCheck.scalarCheckedBinary (fingerprint := "12772128363038701895")
If the operands satisfy a built-in binary operator’s requirements, a valid expression has the result type of that operator. Logical operators can also be subject to restrictions on constant tests, and other operators can require delayed variable reads.
:::
