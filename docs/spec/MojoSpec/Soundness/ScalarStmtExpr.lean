import VersoManual
import MojoGrimoire.Soundness.ScalarStmtExpr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar expressions in statements" =>

:::moduleDocs (fingerprint := "14938294999015793668")
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.expectScalar MojoGrimoire.Soundness.ScalarCheck.copyLastReads (fingerprint := "9826962402167492848")
Matching a scalar against a target type can only succeed when the two types agree. Retrying after a copy error selects an error to report and cannot turn that failed check into success.
:::

:::readable MojoGrimoire.Soundness.checkedScalarCond (fingerprint := "15650899129063258622")
A successful condition check in a scalar source frame derives the condition at Bool and preserves the frame. This includes the folded-test diagnostic on an explicit truth conversion.
:::

:::readable MojoGrimoire.Soundness.checkedScalarPrintArg (fingerprint := "2472166363913862236")
Each accepted scalar print argument has a scalar type. Reading a variable directly for printing, or checking another expression by reference, preserves the frame.
:::

:::readable MojoGrimoire.Soundness.checkedScalarInitValue (fingerprint := "3746665881329765229")
An accepted scalar initializer has the declared target type. The check returns the same frame and covers the diagnostic ordering used for implicit copies.
:::
