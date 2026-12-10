import VersoManual
import MojoGrimoire.Check.PartSplit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.PartSplit`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Splitting a part: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.partTy_cons MojoGrimoire.Check.mem_remainder MojoGrimoire.Check.mem_remainder_from
The parts that stay behind when a part below a part is assigned or moved out are, at each part on the way down, its other fields.
:::

:::readable MojoGrimoire.Check.apart_eq MojoGrimoire.Check.mem_initPart MojoGrimoire.Check.mem_initPart_of_apart MojoGrimoire.Check.mem_initPart_of_split
In a list whose parts are apart, a part at or above another part of the list is that part. Splitting the list at a part keeps the parts apart from it, drops those at or below it, and replaces the one part strictly above it by the other fields on the way down; those are exactly the parts of the split list.
:::

:::readable MojoGrimoire.Check.Apart.below MojoGrimoire.Check.remainder_apart MojoGrimoire.Check.initPart_apart
A part apart from a part is apart from every part below it. When every struct names each of its fields once, the fields split off on the way down are apart, and splitting keeps the parts of a list apart.
:::

:::readable MojoGrimoire.Check.holdsAll_split MojoGrimoire.Check.mem_piecesTo MojoGrimoire.Check.mem_above MojoGrimoire.Check.uninitialize_below
A list holds all of a part above a valid path when it holds the end of the path and each field split off on the way. Building a part from an uninitialized part above it builds each part from there down to the part above the assigned one. In a list whose parts are apart, marking a part uninitialized leaves no other part at or below it.
:::

```pins
MojoGrimoire.Check.partTy_cons 7728124066454069692

MojoGrimoire.Check.mem_remainder 13038360999080868541

MojoGrimoire.Check.mem_remainder_from 10375292322497577712

MojoGrimoire.Check.apart_eq 1521806021642733487

MojoGrimoire.Check.mem_initPart 9780713487606298639

MojoGrimoire.Check.mem_initPart_of_apart 11224296424430889636

MojoGrimoire.Check.mem_initPart_of_split 2902283437624506014

MojoGrimoire.Check.Apart.below 8223564947763032938

MojoGrimoire.Check.remainder_apart 15304864550309145502

MojoGrimoire.Check.initPart_apart 6809786679125776748

MojoGrimoire.Check.holdsAll_split 123539294547116979

MojoGrimoire.Check.mem_piecesTo 16328274011887639665

MojoGrimoire.Check.mem_above 4646394704797705341

MojoGrimoire.Check.uninitialize_below 12698549639846710793
```
