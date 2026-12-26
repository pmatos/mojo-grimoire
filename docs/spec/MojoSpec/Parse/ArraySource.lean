import VersoManual
import MojoGrimoire.Parse.ArraySource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.ArraySource` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Repeating and joining arrays: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.repeatedArraySource
*Rule: `a^.repeat[k]()`.* The new array holds $`k` rows of the elements. The first $`k - 1` rows are copies, made in
order, each in its place. The elements themselves then move into the last row, once each.
:::

:::readable MojoGrimoire.Parse.joinedArraySource
*Rule: `a^.concat(b^)`.* The elements of $`a` and then those of $`b` move into the new array, once each.
:::

:::readable MojoGrimoire.Parse.arraySource?
*Definition: the functions behind both.* $`g` is the function on the array types `ts`; no other name has a text here.
:::

```pins
MojoGrimoire.Parse.repeatedArraySource 3059796303067244427

MojoGrimoire.Parse.joinedArraySource 4796742369050066355

MojoGrimoire.Parse.arraySource? 8607175957694810848
```
