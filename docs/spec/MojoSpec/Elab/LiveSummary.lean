import VersoManual
import MojoGrimoire.Elab.LiveSummary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LiveSummary`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Summaries of liveness: readable blocks" =>

:::moduleDocs
:::

A summary records once how the slots live before a statement or a block
depend on the live slots at its destinations. After the destinations
of loop exits are bound, the remaining input is the set of slots live
after the statement.

:::readable MojoGrimoire.Elab.contains_union MojoGrimoire.Elab.contains_diff MojoGrimoire.Elab.contains_heldBy MojoGrimoire.Elab.any_congr_contains MojoGrimoire.Elab.LiveAtom.eval_congr MojoGrimoire.Elab.LiveFm.eval_congr
*Theorem: membership.* A place is in a union when it is in either list,
and in a difference when it is in the first and not the second; an
assigned part is held by dying slots when one of them lies above it. Lists
with the same members give the same value to each fact and formula.
:::

:::readable MojoGrimoire.Elab.LiveSum MojoGrimoire.Elab.LiveSum.places MojoGrimoire.Elab.LiveSum.fm MojoGrimoire.Elab.LiveSum.mem MojoGrimoire.Elab.LiveSum.placesOutside MojoGrimoire.Elab.LiveSum.substAll MojoGrimoire.Elab.LiveSum.toList MojoGrimoire.Elab.LiveSum.fm_of_not_mem MojoGrimoire.Elab.LiveSum.mem_of_not_mem MojoGrimoire.Elab.LiveSum.mem_congr MojoGrimoire.Elab.LiveSum.contains_toList
*Definition: summaries.* A summary gives a formula to each place it
touches: the place is live before when its formula holds of the slots
live after. Any other place is live before when it is live after and the
summary keeps the slots it does not touch. The live slots it lists (`toList`) are exactly those it finds
live, and lists with the same members give the same live slots.
:::

:::readable MojoGrimoire.Elab.LiveSum.id MojoGrimoire.Elab.LiveSum.id_mem MojoGrimoire.Elab.LiveSum.plain MojoGrimoire.Elab.LiveSum.plain_eval MojoGrimoire.Elab.LiveSum.nub MojoGrimoire.Elab.LiveSum.contains_nub MojoGrimoire.Elab.LiveSum.build MojoGrimoire.Elab.LiveSum.lookup_build MojoGrimoire.Elab.LiveSum.build_mem MojoGrimoire.Elab.LiveSum.ofPlaces MojoGrimoire.Elab.LiveSum.ofPlaces_mem MojoGrimoire.Elab.LiveSum.orSum MojoGrimoire.Elab.LiveSum.orSum_mem
*Definition: simple summaries.* The summary that keeps every slot, the
summary built from a formula for each of some places, the one that makes
some places live whatever is live after, and the one that finds live what
either of two summaries finds live. A summary built from formulas takes
each place once, and leaves out each place whose formula is the one it
gives the places it does not touch, so that it touches only the places
whose liveness it changes.
:::

:::readable MojoGrimoire.Elab.LiveFm.hasOther MojoGrimoire.Elab.LiveSum.otherAt MojoGrimoire.Elab.LiveSum.otherAt_eval MojoGrimoire.Elab.LiveSum.rebaseAtom MojoGrimoire.Elab.LiveSum.rebaseAtom_eval MojoGrimoire.Elab.LiveSum.rebase MojoGrimoire.Elab.LiveSum.rebase_places MojoGrimoire.Elab.LiveSum.rebase_mem MojoGrimoire.Elab.LiveSum.atomThrough MojoGrimoire.Elab.LiveSum.atomThrough_eval MojoGrimoire.Elab.LiveSum.always MojoGrimoire.Elab.LiveSum.news MojoGrimoire.Elab.LiveSum.comp MojoGrimoire.Elab.LiveSum.comp_mem
*Theorem: composing summaries.* The summary of one summary after another
(`comp`) replaces each fact of the first by the formula that gives it
over the slots that the second finds live, gives each place that only the
second touches the second's formula when the first keeps the slots it
does not touch, and finds live what the first finds live before the slots
that the second finds live. A place that both find live whatever is live
after keeps only the entry of the second (`news`), so a place that is read
again and again is counted once. A fact about the
places outside a list names only those of the list that lie where the fact
looks (`otherAt`), and is restated over the places outside the summary's
own touched places (`rebase`), so that the facts of a summary stay as
few as its touched places however many summaries it is made of; a
summary with no such fact is left as it is.
:::

:::readable MojoGrimoire.Elab.LiveSum.Inputs MojoGrimoire.Elab.LiveSum.atLoop MojoGrimoire.Elab.LiveSum.before
*Definition.* Each input describes its destination in terms of the same
set of live slots. In a block, only the normal end of a statement takes the
summary of the remaining statements. Every way out keeps its destination.
On entering a loop body, the slots live after the loop supply `break`.
The slots live at the head supply both `continue` and the end of the body.
An inner loop supplies new destinations for both. An error or a `return`
goes where it goes from the loop.
:::

:::readable MojoGrimoire.Elab.LiveSum.without MojoGrimoire.Elab.LiveSum.without_mem
*Definition.* The summary that takes some places out of the slots live
after, and keeps the others. A `return` needs it for the places that its
value replaces.
:::

```pins
MojoGrimoire.Elab.contains_union 18324887065496046355

MojoGrimoire.Elab.contains_diff 4525487634715501268

MojoGrimoire.Elab.contains_heldBy 10019011316175272585

MojoGrimoire.Elab.any_congr_contains 3967273049244889894

MojoGrimoire.Elab.LiveAtom.eval_congr 4063886549714711288

MojoGrimoire.Elab.LiveFm.eval_congr 14790967247068166409

MojoGrimoire.Elab.LiveSum 3566635781031137185

MojoGrimoire.Elab.LiveSum.places 6347072236497342246

MojoGrimoire.Elab.LiveSum.fm 8310571303371943358

MojoGrimoire.Elab.LiveSum.mem 4696339326968036023

MojoGrimoire.Elab.LiveSum.toList 1290980018827549899

MojoGrimoire.Elab.LiveSum.fm_of_not_mem 7350311440576251726

MojoGrimoire.Elab.LiveSum.mem_of_not_mem 8116590596284103107

MojoGrimoire.Elab.LiveSum.mem_congr 9793710735781883936

MojoGrimoire.Elab.LiveSum.contains_toList 3649005328408834055

MojoGrimoire.Elab.LiveSum.id 4256689740173578111

MojoGrimoire.Elab.LiveSum.id_mem 10904973934710287040

MojoGrimoire.Elab.LiveSum.build 12530270795107270906

MojoGrimoire.Elab.LiveSum.lookup_build 7651698034525257977

MojoGrimoire.Elab.LiveSum.build_mem 6299161523569104212

MojoGrimoire.Elab.LiveSum.ofPlaces 3198060110295486840

MojoGrimoire.Elab.LiveSum.ofPlaces_mem 17608571078002060419

MojoGrimoire.Elab.LiveSum.orSum 8898249770998742055

MojoGrimoire.Elab.LiveSum.orSum_mem 407234385745855280

MojoGrimoire.Elab.LiveSum.rebaseAtom 2853065721682529239

MojoGrimoire.Elab.LiveSum.rebaseAtom_eval 4600320349162562044

MojoGrimoire.Elab.LiveSum.rebase 1985939336251317247

MojoGrimoire.Elab.LiveSum.rebase_places 13905615471273279749

MojoGrimoire.Elab.LiveSum.rebase_mem 15072468261493531059

MojoGrimoire.Elab.LiveSum.atomThrough 15584084478403212590

MojoGrimoire.Elab.LiveSum.atomThrough_eval 2425908332383984718

MojoGrimoire.Elab.LiveSum.comp 18443461007942179256

MojoGrimoire.Elab.LiveSum.comp_mem 8835589484069433662

MojoGrimoire.Elab.LiveSum.placesOutside 7240871226088502250

MojoGrimoire.Elab.LiveSum.substAll 6333014260047804719

MojoGrimoire.Elab.LiveSum.plain 1628872405325116046

MojoGrimoire.Elab.LiveSum.plain_eval 11103088302480360696

MojoGrimoire.Elab.LiveFm.hasOther 3078203636740118148

MojoGrimoire.Elab.LiveSum.nub 15547262294307456124

MojoGrimoire.Elab.LiveSum.contains_nub 15658195628161933752

MojoGrimoire.Elab.LiveSum.Inputs 8932970750509724606

MojoGrimoire.Elab.LiveSum.atLoop 8579558032672858598

MojoGrimoire.Elab.LiveSum.before 11087596834285642226

MojoGrimoire.Elab.LiveSum.without 6844678578755916492

MojoGrimoire.Elab.LiveSum.without_mem 15273082955909434594

MojoGrimoire.Elab.LiveSum.otherAt 2756741605509915937

MojoGrimoire.Elab.LiveSum.otherAt_eval 651287389985392426

MojoGrimoire.Elab.LiveSum.always 8293522415544208750

MojoGrimoire.Elab.LiveSum.news 3531321087481200205
```
