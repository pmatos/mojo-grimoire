import VersoManual
import MojoGrimoire.Soundness.CheckMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking the entry point" =>

:::moduleDocs (fingerprint := "17366476490499992174")
:::

:::readable MojoGrimoire.Soundness.accepted_phases (fingerprint := "12705420851103616722")
Acceptance of a program supplies the missing-return reports from the type phase and a successful flow check using those reports.
:::

:::readable MojoGrimoire.Soundness.mainDecl MojoGrimoire.Soundness.mainStart (fingerprint := "5291175039503036101")
The entry point has no parameters and returns None. Each ordinary phase begins its body with an empty frame, reachable control flow, and the checks for variable lifetimes at their ends.
:::

:::readable MojoGrimoire.Soundness.declBodies_main MojoGrimoire.Soundness.checkTypes_main MojoGrimoire.Soundness.checkFlow_main (fingerprint := "11427494807329652688")
When the only declaration is main, both phases visit its body. A successful flow check includes the full lifetime check, even when the type phase recorded a missing return.
:::

:::readable MojoGrimoire.Soundness.checkFun_main_block MojoGrimoire.Soundness.accepted_main_blocks (fingerprint := "10665127875946939570")
For a program whose only declaration is a parameterless main, acceptance supplies successful type and flow checks of its entire block from their initial states. This also covers a hand-built program with incomplete declaration-order metadata.
:::
