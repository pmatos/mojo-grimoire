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
depend on those live after it, so that they can be read off for any slots
live after it without walking the statement again.

:::readable MojoGrimoire.Elab.contains_union MojoGrimoire.Elab.contains_diff MojoGrimoire.Elab.contains_heldBy MojoGrimoire.Elab.any_congr_contains MojoGrimoire.Elab.LiveAtom.eval_congr MojoGrimoire.Elab.LiveFm.eval_congr
*Theorem: membership.* A place is in a union when it is in either list,
and in a difference when it is in the first and not the second; an
assigned part is held by dying slots when one of them lies above it. Lists
with the same members give the same value to each fact and formula.
:::

:::readable MojoGrimoire.Elab.LiveSum MojoGrimoire.Elab.LiveSum.places MojoGrimoire.Elab.LiveSum.fm MojoGrimoire.Elab.LiveSum.mem MojoGrimoire.Elab.LiveSum.toList MojoGrimoire.Elab.LiveSum.lookup_eq_none MojoGrimoire.Elab.LiveSum.fm_of_not_mem MojoGrimoire.Elab.LiveSum.mem_of_not_mem MojoGrimoire.Elab.LiveSum.mem_congr MojoGrimoire.Elab.LiveSum.contains_toList
*Definition: summaries.* A summary gives a formula to each place it
touches: the place is live before when its formula holds of the slots
live after. Any other place is live before when it is live after and the
summary keeps the slots it does not touch, as a statement that does not
return does. The live slots it lists (`toList`) are exactly those it finds
live, and lists with the same members give the same live slots.
:::

:::readable MojoGrimoire.Elab.LiveSum.id MojoGrimoire.Elab.LiveSum.id_mem MojoGrimoire.Elab.LiveSum.build MojoGrimoire.Elab.LiveSum.lookup_build MojoGrimoire.Elab.LiveSum.build_mem MojoGrimoire.Elab.LiveSum.ofPlaces MojoGrimoire.Elab.LiveSum.ofPlaces_mem MojoGrimoire.Elab.LiveSum.orSum MojoGrimoire.Elab.LiveSum.orSum_mem
*Definition: simple summaries.* The summary that keeps every slot, the
summary built from a formula for each of some places, the one that makes
some places live whatever is live after, and the one that finds live what
either of two summaries finds live.
:::

:::readable MojoGrimoire.Elab.LiveSum.rebaseAtom MojoGrimoire.Elab.LiveSum.rebaseAtom_eval MojoGrimoire.Elab.LiveSum.lookup_map_snd MojoGrimoire.Elab.LiveSum.rebase MojoGrimoire.Elab.LiveSum.rebase_places MojoGrimoire.Elab.LiveSum.rebase_mem MojoGrimoire.Elab.LiveSum.atomThrough MojoGrimoire.Elab.LiveSum.atomThrough_eval MojoGrimoire.Elab.LiveSum.comp MojoGrimoire.Elab.LiveSum.comp_mem
*Theorem: composing summaries.* The summary of one summary after another
(`comp`) replaces each fact of the first by the formula that gives it
over the slots that the second finds live, and finds live what the first
finds live before the slots that the second finds live. A fact about the
places outside a list is restated over the places outside the summary's
own touched places (`rebase`), so that the facts of a summary stay as
few as its touched places however many summaries it is made of.
:::

```pins
MojoGrimoire.Elab.contains_union 18324887065496046355

MojoGrimoire.Elab.contains_diff 4525487634715501268

MojoGrimoire.Elab.contains_heldBy 10019011316175272585

MojoGrimoire.Elab.any_congr_contains 3967273049244889894

MojoGrimoire.Elab.LiveAtom.eval_congr 4063886549714711288

MojoGrimoire.Elab.LiveFm.eval_congr 14790967247068166409

MojoGrimoire.Elab.LiveSum 3566635781031137185

MojoGrimoire.Elab.LiveSum.places 7638248121993786036

MojoGrimoire.Elab.LiveSum.fm 9667012152628700163

MojoGrimoire.Elab.LiveSum.mem 11633457065987922899

MojoGrimoire.Elab.LiveSum.toList 15280621525322277868

MojoGrimoire.Elab.LiveSum.lookup_eq_none 13623932715468766734

MojoGrimoire.Elab.LiveSum.fm_of_not_mem 7350311440576251726

MojoGrimoire.Elab.LiveSum.mem_of_not_mem 8116590596284103107

MojoGrimoire.Elab.LiveSum.mem_congr 9793710735781883936

MojoGrimoire.Elab.LiveSum.contains_toList 3649005328408834055

MojoGrimoire.Elab.LiveSum.id 8027596233647878848

MojoGrimoire.Elab.LiveSum.id_mem 10904973934710287040

MojoGrimoire.Elab.LiveSum.build 12656680789185015077

MojoGrimoire.Elab.LiveSum.lookup_build 13322864326709196133

MojoGrimoire.Elab.LiveSum.build_mem 6299161523569104212

MojoGrimoire.Elab.LiveSum.ofPlaces 4036756689126689088

MojoGrimoire.Elab.LiveSum.ofPlaces_mem 17608571078002060419

MojoGrimoire.Elab.LiveSum.orSum 5722158430076664209

MojoGrimoire.Elab.LiveSum.orSum_mem 407234385745855280

MojoGrimoire.Elab.LiveSum.rebaseAtom 13805790940888117332

MojoGrimoire.Elab.LiveSum.rebaseAtom_eval 4600320349162562044

MojoGrimoire.Elab.LiveSum.lookup_map_snd 17465202684567838344

MojoGrimoire.Elab.LiveSum.rebase 15812433575738046063

MojoGrimoire.Elab.LiveSum.rebase_places 13905615471273279749

MojoGrimoire.Elab.LiveSum.rebase_mem 15072468261493531059

MojoGrimoire.Elab.LiveSum.atomThrough 15047117002636593881

MojoGrimoire.Elab.LiveSum.atomThrough_eval 2425908332383984718

MojoGrimoire.Elab.LiveSum.comp 17079114666113965086

MojoGrimoire.Elab.LiveSum.comp_mem 8835589484069433662
```
