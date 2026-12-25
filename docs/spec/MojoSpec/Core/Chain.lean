import VersoManual
import MojoGrimoire.Core.Chain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Chain`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Chained comparisons: readable blocks" =>

:::moduleDocs
:::

`a < b < c` compares neighbors from the left and stops at the first comparison
that is false, so `c` is evaluated only when `a < b` holds, and `b` once.

:::readable MojoGrimoire.Core.chainCall MojoGrimoire.Core.chainMiddle MojoGrimoire.Core.chainMisfit
*Definition: chains.* A chain is a list of comparisons, in which the left
operand of each but the first stands for the right operand of the one before it.
:::

:::readable MojoGrimoire.Core.joinLinks MojoGrimoire.Core.joinChains
*Definition: the claim of a chain.* In a condition that is known before the
program runs, a chain claims what `and` makes of its comparisons: `0 < n < 5`
claims `0 < n and n < 5`.
:::

:::readable MojoGrimoire.Core.storedCall MojoGrimoire.Core.mutableCall MojoGrimoire.Core.noOperator
*Definition: marks of assignments.* Three names that no program can write stand for what only
the types tell: the value of an element that was just assigned, the claim that a place can
change, and the operator that `var` or `ref` would be between two operands.
:::

```pins

MojoGrimoire.Core.chainCall 13810304674229190220

MojoGrimoire.Core.chainMiddle 179539838813637623

MojoGrimoire.Core.chainMisfit 8049826986728224245

MojoGrimoire.Core.joinLinks 1717392255461199992

MojoGrimoire.Core.joinChains 6264376238790549481

MojoGrimoire.Core.storedCall 11339288010630652178

MojoGrimoire.Core.mutableCall 2512259899596246823

MojoGrimoire.Core.noOperator 10971869057258352736
```
