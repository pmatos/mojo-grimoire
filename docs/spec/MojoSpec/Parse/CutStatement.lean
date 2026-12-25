import VersoManual
import MojoGrimoire.Parse.CutStatement
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.CutStatement`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "A body cut at a statement: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.HeldBlock MojoGrimoire.Parse.Start MojoGrimoire.Parse.bodyStarts MojoGrimoire.Parse.syntaxPrefix MojoGrimoire.Parse.syntaxName MojoGrimoire.Parse.markedLine MojoGrimoire.Parse.endBlocks MojoGrimoire.Parse.cutAt
*Definition: a body with an error at a statement.* The statements of a body start
at its first token, after the end of a line, after a `;` and after the `:` of a
header with a block. A line that is deeper than the one before it, where no
header calls for a block, is a statement of its own. The error of a statement
stands in its place and ends the body: each block that is open there ends with
it, and an open `try` gets an empty `except`.
:::

:::readable MojoGrimoire.Parse.chainHeads MojoGrimoire.Parse.headsAt MojoGrimoire.Parse.caseHeads MojoGrimoire.Parse.matchHeadsAt MojoGrimoire.Parse.cutMatch
*Rule: heads come before blocks.* The conditions of a chain of `if`,
`elif` and `else` are read before all of its blocks. So an error in a later
condition, or a missing `:` after `else`, comes before the errors in the
blocks above it, and it stands in the place of the whole chain.

What a `match` takes is evaluated first. Then the heads of all its cases are read,
before the pattern or the block of any of them is looked at. So an error in a
later head comes before the errors in the blocks above it, but after one in what
the `match` takes.
:::

:::readable MojoGrimoire.Parse.cutInside MojoGrimoire.Parse.cutTry MojoGrimoire.Parse.cutManagers
*Rule: an error at the end of a block, or between managers.* The managers of a
`with` are read one by one. An `except` that is an error comes after the block of its
`try`. When no `except` and no `finally` follows the block of a `try`, that error
stands at the end of the block. Nothing catches what the block raises then, so in a
function that raises nothing a call that may raise is an error that comes first.
:::

```pins
MojoGrimoire.Parse.HeldBlock 13547228452080903431

MojoGrimoire.Parse.Start 8302208747228197501

MojoGrimoire.Parse.bodyStarts 2704848825864269947

MojoGrimoire.Parse.syntaxPrefix 1289125699537322682

MojoGrimoire.Parse.syntaxName 2441883186114165768

MojoGrimoire.Parse.markedLine 6461386226292052601

MojoGrimoire.Parse.endBlocks 3421058543875591573

MojoGrimoire.Parse.cutAt 17106805266124608895

MojoGrimoire.Parse.chainHeads 1530769069943676444

MojoGrimoire.Parse.headsAt 15551415779733821349

MojoGrimoire.Parse.caseHeads 7798820567802820302

MojoGrimoire.Parse.matchHeadsAt 4593473506538709268

MojoGrimoire.Parse.cutMatch 7943909370269332641

MojoGrimoire.Parse.cutInside 9310582483237751551

MojoGrimoire.Parse.cutTry 2488973782810797701

MojoGrimoire.Parse.cutManagers 4768353941752320895
```
