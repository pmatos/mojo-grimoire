import VersoManual
import MojoGrimoire.Soundness.ScalarPrint
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printing scalar arguments" =>

:::moduleDocs (fingerprint := "8488894446783153497")
:::

Printing evaluates the arguments in their written order and emits a single line.

:::readable MojoGrimoire.Soundness.Gives.mapList (fingerprint := "10055775644460519595")
Evaluating a list of independent read-only arguments preserves the machine and supplies a result for each argument in order when evaluation finishes.
:::

:::readable MojoGrimoire.Soundness.printScalar MojoGrimoire.Soundness.execScalarPrint (fingerprint := "4328814705568340405")
Printing first prepares the scalar operands, then loads each value and obtains its text. All scalar operands load at the usual rank. Emitting the joined line preserves the local environment and its store cells.
:::
