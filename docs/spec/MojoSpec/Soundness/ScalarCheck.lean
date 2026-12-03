import VersoManual
import MojoGrimoire.Soundness.ScalarCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar variables" =>

:::moduleDocs (fingerprint := "6415783692314536783")
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.indicesOf_var MojoGrimoire.Soundness.ScalarCheck.lookup_found MojoGrimoire.Soundness.ScalarCheck.typeOf_var (fingerprint := "6134703406487713033")
A plain variable has no index expressions to check. A successful name lookup retrieves its binding and the type of its place, preserving the checker state.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.bindOk MojoGrimoire.Soundness.ScalarCheck.bindError (fingerprint := "2196382748552196292")
When two checker actions run in sequence, success supplies the first result and its state to the next action. An error stops the sequence.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.readPlace_owned MojoGrimoire.Soundness.ScalarCheck.readPlace_unreadable MojoGrimoire.Soundness.ScalarCheck.usePlace_unreadable (fingerprint := "6822838075660580002")
Reading an owned variable checks that the whole value is initialized and that no part has been moved. The flow checker rejects a failed read in both copy and reference modes.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.implicitScalar MojoGrimoire.Soundness.ScalarCheck.usePlace_readable (fingerprint := "8855205291516285582")
Integers and Booleans can be copied implicitly. Reading or copying an available scalar gives its declared type and preserves the state.
:::

:::readable MojoGrimoire.Soundness.unknownVariable (fingerprint := "9601866331552366709")
Looking up a missing name rejects the expression in both copy and reference modes.
:::

:::readable MojoGrimoire.Soundness.checkedVariable (fingerprint := "9122645545172150454")
When an owned integer or Boolean variable passes the flow check, its type is its declared type. The check leaves the state unchanged, and the whole variable is definitely initialized.
:::

:::readable MojoGrimoire.Soundness.evalCheckedVariable (fingerprint := "6466882660847527481")
In a frame of owned scalars that agrees with the store, checking a live variable and evaluating it yields a value of its checked type or exhausts a budget. A successful read preserves the machine.
:::
