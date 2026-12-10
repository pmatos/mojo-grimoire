import VersoManual
import MojoGrimoire.Elab.LiveSummaryStmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LiveSummaryStmt`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Summaries of statements: readable blocks" =>

:::moduleDocs
:::

The summary of a statement follows the slots live before it as `liveStmt`
gives them: those of a simple statement from what it uses and defines,
those of an `if` from its branches, and those of a loop from its body.

:::readable MojoGrimoire.Elab.LiveSum.strictPrefixes MojoGrimoire.Elab.LiveSum.mem_strictPrefixes MojoGrimoire.Elab.LiveSum.belowPlace_iff MojoGrimoire.Elab.LiveSum.aboveOutside MojoGrimoire.Elab.LiveSum.aboveOutside_eval
*Definition: places above a part.* A place lies strictly above an
assigned part when it is in the same variable at a strict prefix of the
part's path. The fact that a slot live after a statement, outside some
known places, lies above a part is a disjunction over those prefixes.
:::

:::readable MojoGrimoire.Elab.LiveSum.heldBelow MojoGrimoire.Elab.LiveSum.heldBelow_eval MojoGrimoire.Elab.LiveSum.heldFm MojoGrimoire.Elab.LiveSum.heldBy_eval
*Definition: held parts.* An assigned part is live before a statement
where a slot that dies at it lies above the part, as `heldBy` says: one of
the places the statement touches, when its formula says it dies, or a slot
live after it outside them, where only the slots outside them can die.
:::

:::readable MojoGrimoire.Elab.LiveSum.simple MojoGrimoire.Elab.LiveSum.simple_mem
*Theorem: simple statements.* The summary of a simple statement that uses
some places, defines others and removes some from those live after finds
live the slots it uses, those live after that it does not define, and the
parts that a slot dying at it holds, as `withHeld` does.
:::

:::readable MojoGrimoire.Elab.LiveSum.ifSum MojoGrimoire.Elab.LiveSum.ifSum_mem MojoGrimoire.Elab.LiveSum.loopSum MojoGrimoire.Elab.LiveSum.loopSum_mem
*Theorem: `if` and loops.* The summary of an `if` finds live what its
test uses, what either branch finds live, and the parts that a slot dying
at the start of either branch holds. The summary of a loop finds live the
slots live at the head of a first iteration that starts with what its test
uses and what is live after the loop, and those of a second iteration that
starts with those and the parts that a slot dying at either edge holds,
as `liveStmt` does.
:::

```pins
MojoGrimoire.Elab.LiveSum.strictPrefixes 2877462932788718363

MojoGrimoire.Elab.LiveSum.mem_strictPrefixes 7995315941163646932

MojoGrimoire.Elab.LiveSum.belowPlace_iff 2102193450919626885

MojoGrimoire.Elab.LiveSum.aboveOutside 6544677823465821823

MojoGrimoire.Elab.LiveSum.aboveOutside_eval 821750495693795620

MojoGrimoire.Elab.LiveSum.heldBelow 11563988617089794731

MojoGrimoire.Elab.LiveSum.heldBelow_eval 17512292272887905984

MojoGrimoire.Elab.LiveSum.heldFm 16394716197835592975

MojoGrimoire.Elab.LiveSum.heldBy_eval 9488452353417074195

MojoGrimoire.Elab.LiveSum.simple 16574678379841322908

MojoGrimoire.Elab.LiveSum.simple_mem 1124955721343578610

MojoGrimoire.Elab.LiveSum.ifSum 16747988206175078334

MojoGrimoire.Elab.LiveSum.ifSum_mem 1473630325877189838

MojoGrimoire.Elab.LiveSum.loopSum 11065180181852092056

MojoGrimoire.Elab.LiveSum.loopSum_mem 12589437494630042595
```
