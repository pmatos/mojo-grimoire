import VersoManual
import MojoGrimoire.Soundness.ScalarUnaryCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar variables and unary expressions" =>

:::moduleDocs (fingerprint := "4682666082714264844")
:::

:::readable MojoGrimoire.Soundness.scalarVariableReads (fingerprint := "14751818479033005309")
In a frame of owned scalars, a successful flow check of a variable supplies its declared type and proves it is initialized. Reading the variable preserves the whole checker state.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.unaryTyOfMethod MojoGrimoire.Soundness.scalarUnaryReads (fingerprint := "6343555102016837366")
A unary operator that the checker accepts on a typed scalar operand satisfies the built-in unary typing rule. Its operand diagnostics and the folded-test check leave the returned frame unchanged.
:::
