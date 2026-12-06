import VersoManual
import MojoGrimoire.Soundness.ScalarPrint
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printing scalar arguments" =>

:::moduleDocs (fingerprint := "14355836147627562131")
:::

A print of scalar arguments either exhausts its budget or succeeds, overwriting the store for the variables; an argument may call a function, which adds cells and may overwrite the scalars of variables passed `mut`.

:::readable MojoGrimoire.Soundness.Gives.mapList MojoGrimoire.Soundness.Executes.mapList (fingerprint := "12042328137521321109")
Evaluating a list of independent read-only arguments preserves the machine and supplies a result for each argument in order when evaluation finishes. Evaluating arguments that may overwrite the store, one after another, supplies a result for each that still holds in the store the last one leaves.
:::

:::readable MojoGrimoire.Soundness.printScalar MojoGrimoire.Soundness.execScalarPrint (fingerprint := "9277260642480399697")
Printing first prepares the scalar operands in order, each of which may call a function, then loads each value and obtains its text. Emitting the line preserves the local environment and overwrites the store for the variables.
:::
