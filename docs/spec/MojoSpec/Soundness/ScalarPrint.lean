import VersoManual
import MojoGrimoire.Soundness.ScalarPrint
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printing scalar arguments" =>

:::moduleDocs (fingerprint := "17811385952455221066")
:::

A print of scalar arguments either exhausts its budget or succeeds without changing the store.

:::readable MojoGrimoire.Soundness.Gives.mapList (fingerprint := "10055775644460519595")
Evaluating a list of independent read-only arguments preserves the machine and supplies a result for each argument in order when evaluation finishes.
:::

:::readable MojoGrimoire.Soundness.printScalar MojoGrimoire.Soundness.execScalarPrint (fingerprint := "11862422948141110230")
Printing first prepares the scalar operands, then loads each value and obtains its text. Emitting the line preserves the local environment and the whole store.
:::
