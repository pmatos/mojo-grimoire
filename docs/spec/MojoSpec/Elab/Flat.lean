import VersoManual
import MojoGrimoire.Elab.Flat
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Flat`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "Writes in straight-line blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.Flat.simple MojoGrimoire.Elab.Flat.candidates MojoGrimoire.Elab.Flat.candidates_cover
*Definition.* A simple statement contains no child block. An initialized
declaration can retain the assigned parts of its variable. An assignment
can retain the proper parts among the slots it defines. A store through
a reference defines no slot of its own. These candidates cover every
proper part the statement defines.
:::

:::readable MojoGrimoire.Elab.Flat.writes MojoGrimoire.Elab.Flat.retained_eq
*Theorem.* For each candidate that is a proper part, ask whether the
remaining statements replace it. The question uses the bindings in
scope after the current statement. Keeping just the positive answers
preserves the exact list of parts retained by the statement.

The count charges the search for candidates, the inspections of those
candidates and the work of each question. It includes measuring both
list lengths and allows a full scan of the answers for every candidate,
even when the first entry matches.
:::

:::readable MojoGrimoire.Elab.Flat.Result MojoGrimoire.Elab.Flat.run MojoGrimoire.Elab.Flat.run_sum
*Theorem.* As a block is made explicit from its end, each statement
receives the live slots on entry to the remaining block and the answers
it needs about writes there. Adding the current statement's writes
produces the same open summary, including its construction cost, as
summarizing the block on its own. The cost of reading the summaries
is counted separately.
:::

```pins
MojoGrimoire.Elab.Flat.simple 17432952295744969529

MojoGrimoire.Elab.Flat.candidates 6803883002939308447

MojoGrimoire.Elab.Flat.candidates_cover 18025616244164052615

MojoGrimoire.Elab.Flat.writes 15415126130320273417

MojoGrimoire.Elab.Flat.retained_eq 18089694149057785390

MojoGrimoire.Elab.Flat.Result 17565808747731433694

MojoGrimoire.Elab.Flat.run 12620493648043530213

MojoGrimoire.Elab.Flat.run_sum 10972248699202653668
```
