import VersoManual
import MojoGrimoire.Soundness.CheckMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the entry point" =>

:::moduleDocs (fingerprint := "17366476490499992174")
:::

For a program consisting of one parameterless main, both type validation and lifetime validation cover the entire function body.

:::readable MojoGrimoire.Soundness.accepted_phases (fingerprint := "12705420851103616722")
Acceptance of a program supplies the missing-return reports from the type phase and a successful flow check using those reports.
:::

:::readable MojoGrimoire.Soundness.mainDecl MojoGrimoire.Soundness.mainStart (fingerprint := "5291175039503036101")
The entry point has no parameters and returns None. Type and flow validation each start its body with an empty frame, reachable control flow and the lifetime obligations that apply at the end of a variable’s lifetime.
:::

:::readable MojoGrimoire.Soundness.declBodies_main MojoGrimoire.Soundness.checkTypes_main MojoGrimoire.Soundness.checkFlow_main (fingerprint := "11427494807329652688")
When the only declaration is main, both phases visit its body. A successful flow check includes the full lifetime check, even when the type phase recorded a missing return.
:::

:::readable MojoGrimoire.Soundness.checkFun_main_block MojoGrimoire.Soundness.accepted_main_blocks (fingerprint := "10665127875946939570")
If this program is valid, its whole body passes type and flow validation from their initial states. These conditions also hold when the recorded declaration order is incomplete.
:::
