import VersoManual
import MojoGrimoire.Soundness.ScalarCheckExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Deriving scalar expression types from the flow checker" =>

:::moduleDocs (fingerprint := "13331961664873406794")
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.sameScalar MojoGrimoire.Soundness.ScalarCheck.scalarRightParam (fingerprint := "11216179909377993447")
On scalar operands the same-struct logical rule cannot apply. An integer-literal overload checks its right operand as an Int argument. Other scalar operators use the ordinary expression check for their right operand.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.leftTestReads MojoGrimoire.Soundness.ScalarCheck.requireCopyReads (fingerprint := "1966127531491690518")
A scalar test of the left operand and a required implicit copy can each reject the expression. On success both preserve the frame.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.binaryOperandReads (fingerprint := "10348676263567872301")
The binary checker checks the right operand according to the operator's calling convention. When the selected right-operand path preserves the frame, both operand derivations give the ordinary binary result type.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.sourceLogicTemps (fingerprint := "7919504543606465357")
A source frame contains no reserved temporary names, and a source logical operation has no annotated drops. In that case the short-circuit lifetime check runs its right-operand check directly.
:::

:::readable MojoGrimoire.Soundness.scalarBinaryReads (fingerprint := "11965543752967290562")
A successful flow check of a binary expression in a source frame derives its result at the types of its two operands. Both operands must type-check even when a logical operator may skip evaluating the right operand at run time.
:::

:::readable MojoGrimoire.Soundness.checkedScalarExpr (fingerprint := "983314197393676422")
In a frame of owned Int and Bool variables with no reserved temporary names, every scalar expression accepted by the flow checker has a scalar typing derivation at its returned type, and the entire frame is preserved. The result holds for either reference mode and at every flow stage.
:::
