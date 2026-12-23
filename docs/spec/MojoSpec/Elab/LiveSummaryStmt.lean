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

:::readable MojoGrimoire.Elab.LiveSum.ifSumHeld MojoGrimoire.Elab.LiveSum.ifSumHeld_mem MojoGrimoire.Elab.LiveSum.addsOnly MojoGrimoire.Elab.LiveSum.addsOnly_mem MojoGrimoire.Elab.LiveSum.addBranch MojoGrimoire.Elab.LiveSum.addBranch_mem MojoGrimoire.Elab.LiveSum.ifSum MojoGrimoire.Elab.LiveSum.ifSum_mem
*Theorem.* The summary of an `if` finds live what its test uses, what
either branch finds live, and the parts that a slot dying at the start
of either branch holds. If there are no assigned parts and both branches
only add slots, the longer summary can be kept as it stands. Only the
places in the test and the shorter summary that are absent from the
longer one need to be added.
:::

:::readable MojoGrimoire.Elab.LiveSum.loopSum MojoGrimoire.Elab.LiveSum.loopSum_mem
*Theorem.* A loop starts with the slots its test uses and those live after it.
The first pass through the body finds which slots die at either loop
edge. The second includes the parts that those slots hold. In each pass,
a `continue` takes the head for that pass, while a `break` keeps the slots
live after the loop. The resulting summary finds exactly the slots
`liveStmt` finds. If no parts are assigned, the two passes have the same
head and the first pass suffices.
:::

:::readable MojoGrimoire.Elab.LiveSum.foreverSum MojoGrimoire.Elab.LiveSum.foreverSum_mem
*Theorem.* A loop whose test is never false is left by a `break` alone. Its
summary starts with the slots its test uses, and takes those live after the
loop only from a `break`. One pass through the body suffices, since no slot
dies between the test and what follows the loop.
:::

```pins
MojoGrimoire.Elab.LiveSum.ifSumHeld 425825896502131333

MojoGrimoire.Elab.LiveSum.ifSumHeld_mem 10799640268080442637

MojoGrimoire.Elab.LiveSum.addsOnly 11738034065853622955

MojoGrimoire.Elab.LiveSum.addsOnly_mem 6381939594034167747

MojoGrimoire.Elab.LiveSum.addBranch 10626920408973209126

MojoGrimoire.Elab.LiveSum.addBranch_mem 12524526730675023510

MojoGrimoire.Elab.LiveSum.strictPrefixes 15591953464104760065

MojoGrimoire.Elab.LiveSum.mem_strictPrefixes 7995315941163646932

MojoGrimoire.Elab.LiveSum.belowPlace_iff 2102193450919626885

MojoGrimoire.Elab.LiveSum.aboveOutside 6738864005379827838

MojoGrimoire.Elab.LiveSum.aboveOutside_eval 821750495693795620

MojoGrimoire.Elab.LiveSum.heldBelow 13387464721487760002

MojoGrimoire.Elab.LiveSum.heldBelow_eval 17512292272887905984

MojoGrimoire.Elab.LiveSum.heldFm 2148920461992657471

MojoGrimoire.Elab.LiveSum.heldBy_eval 9488452353417074195

MojoGrimoire.Elab.LiveSum.simple 2092841759459702811

MojoGrimoire.Elab.LiveSum.simple_mem 1124955721343578610

MojoGrimoire.Elab.LiveSum.ifSum 17053410089870126239

MojoGrimoire.Elab.LiveSum.ifSum_mem 1473630325877189838

MojoGrimoire.Elab.LiveSum.loopSum 8565889958477412990

MojoGrimoire.Elab.LiveSum.loopSum_mem 8206761574218033785

MojoGrimoire.Elab.LiveSum.foreverSum 12989312234135466111

MojoGrimoire.Elab.LiveSum.foreverSum_mem 13738090506407174357
```
