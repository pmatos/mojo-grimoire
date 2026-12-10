import VersoManual
import MojoGrimoire.Check.EndBranches
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.EndBranches`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Ending after a conditional or a loop: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.Widens.join_left MojoGrimoire.Check.Widens.join_right MojoGrimoire.Check.Widens.joinMay_left MojoGrimoire.Check.Widens.joinMay_right
The record after the join of two branches widens each branch’s record. The record at the head of a loop widens the record before the loop, and the record that its body leaves when the uninitialized parts before the loop cover the body’s.
:::

:::readable MojoGrimoire.Check.mayEnd_of_widens MojoGrimoire.Check.mayEnd_join_left MojoGrimoire.Check.mayEnd_join_right MojoGrimoire.Check.mayEnd_loop_left MojoGrimoire.Check.mayEnd_loop_right MojoGrimoire.Check.joinStates_vars
So when a variable may end after a conditional, it may end at the end of each branch whose record has linked marks. After a loop it may end before the loop, and at the end of the body when the uninitialized parts before the loop cover those of the body. Two branches that both reach their end join variable by variable.
:::

```pins
MojoGrimoire.Check.Widens.join_left 9533264792790762192

MojoGrimoire.Check.Widens.join_right 12060511540626260937

MojoGrimoire.Check.Widens.joinMay_left 5643920588164679375

MojoGrimoire.Check.Widens.joinMay_right 1214930236523210302

MojoGrimoire.Check.mayEnd_of_widens 10503331824646224970

MojoGrimoire.Check.mayEnd_join_left 8194649781036587821

MojoGrimoire.Check.mayEnd_join_right 11304095072843081707

MojoGrimoire.Check.mayEnd_loop_left 198996518225647546

MojoGrimoire.Check.mayEnd_loop_right 14998805027947769643

MojoGrimoire.Check.joinStates_vars 13037678900843762695
```
