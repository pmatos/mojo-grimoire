import VersoManual
import MojoGrimoire.Soundness.ScalarPrint
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printing scalar arguments" =>

:::moduleDocs (fingerprint := "15608034438602756630")
:::

A print of scalar arguments either exhausts its budget or succeeds, keeping every cell of the store; an argument may call a function, which only adds cells.

:::readable MojoGrimoire.Soundness.Gives.mapList MojoGrimoire.Soundness.Executes.mapList (fingerprint := "18398802943599364934")
Evaluating a list of independent read-only arguments preserves the machine and supplies a result for each argument in order when evaluation finishes. Evaluating arguments that may extend the store, one after another, supplies a result for each that still holds in the store the last one leaves.
:::

:::readable MojoGrimoire.Soundness.printScalar MojoGrimoire.Soundness.execScalarPrint (fingerprint := "5273391342589906763")
Printing first prepares the scalar operands in order, each of which may call a function, then loads each value and obtains its text. Emitting the line preserves the local environment and keeps every cell of the store.
:::
