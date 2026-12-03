import VersoManual
import MojoGrimoire.Soundness.ScalarBinaryOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking binary operands and their locations" =>

:::moduleDocs (fingerprint := "12606556229636179423")
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableRead MojoGrimoire.Soundness.ScalarCheck.scalarPlaces MojoGrimoire.Soundness.ScalarCheck.scalarLateLocs (fingerprint := "15232761990962999361")
A variable checked by reference reads its place directly. The only location a scalar expression can read late is the variable itself when it is the entire operand.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.markReads MojoGrimoire.Soundness.ScalarCheck.unchangedAtMark (fingerprint := "9692278121071330475")
A mark records the current number of place changes. Checking for changes since a mark taken in the same frame leaves the frame intact.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.expectInt MojoGrimoire.Soundness.ScalarCheck.resultCopyReads MojoGrimoire.Soundness.ScalarCheck.locOfValue MojoGrimoire.Soundness.ScalarCheck.scalarIntArgument (fingerprint := "3449258885216247219")
A non-logical operator of an integer literal checks its right operand as a read argument of type Int. A variable uses the place check. A scalar value expression has no result location, so successful checking establishes that its own type is Int.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.recheckOne MojoGrimoire.Soundness.ScalarCheck.recheckBoth MojoGrimoire.Soundness.ScalarCheck.scalarLiteralLocs MojoGrimoire.Soundness.ScalarCheck.recheckNoLiterals (fingerprint := "9929261532568131193")
When both scalar operands preserve their starting frame, their late variable reads use the original mark. They have no literal elements to recheck.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.binaryTyOfMethod MojoGrimoire.Soundness.ScalarCheck.scalarCheckedBinary (fingerprint := "1801935035896503835")
A successful binary result check on scalar operands agrees with the built-in operator type. This includes the folded-test check for logical operators and the late reads for other operators.
:::
