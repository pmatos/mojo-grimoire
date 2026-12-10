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

:::moduleDocs (fingerprint := "4205275755481647510")
:::

:::readable MojoGrimoire.Check.partTy_cons MojoGrimoire.Check.mem_remainder MojoGrimoire.Check.mem_remainder_from (fingerprint := "9752397335342860337")
The parts that stay behind when a part below a part is assigned or moved out are, at each part on the way down, its other fields.
:::

:::readable MojoGrimoire.Check.apart_eq MojoGrimoire.Check.mem_initPart MojoGrimoire.Check.mem_initPart_of_apart MojoGrimoire.Check.mem_initPart_of_split (fingerprint := "9902695761827855193")
In a list whose parts are apart, a part at or above another part of the list is that part. Splitting the list at a part keeps the parts apart from it, drops those at or below it, and replaces the one part strictly above it by the other fields on the way down; those are exactly the parts of the split list.
:::

:::readable MojoGrimoire.Check.Apart.below MojoGrimoire.Check.remainder_apart MojoGrimoire.Check.initPart_apart (fingerprint := "7208690828238763468")
A part apart from a part is apart from every part below it. When every struct names each of its fields once, the fields split off on the way down are apart, and splitting keeps the parts of a list apart.
:::

:::readable MojoGrimoire.Check.holdsAll_split MojoGrimoire.Check.mem_piecesTo MojoGrimoire.Check.mem_above MojoGrimoire.Check.uninitialize_below (fingerprint := "9961368274843022305")
A list holds all of a part above a valid path when it holds the end of the path and each field split off on the way. Building a part from an uninitialized part above it builds each part from there down to the part above the assigned one. In a list whose parts are apart, marking a part uninitialized leaves no other part at or below it.
:::
