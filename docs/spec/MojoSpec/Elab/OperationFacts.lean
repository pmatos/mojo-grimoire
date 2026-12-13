import VersoManual
import MojoGrimoire.Elab.OperationFacts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Elab.OperationFacts` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "What elaboration returns: readable blocks" =>

:::moduleDocs
:::

The destruction of values returns, with each explicit expression, facts
about the expression that it collects from those of the operands. These
lemmas say that the facts are those that walking the whole expression would
give.

:::readable MojoGrimoire.Elab.droppedIn_withDropsOf
*Lemma.* An operation that the destruction of values wraps destroys what its wrapper
names, then what its operands destroy.
:::

:::readable MojoGrimoire.Elab.elabExpr_uses MojoGrimoire.Elab.elabOps_uses MojoGrimoire.Elab.elabLate_uses MojoGrimoire.Elab.elabExpr_dropped MojoGrimoire.Elab.elabOps_dropped MojoGrimoire.Elab.elabLate_dropped
*Lemma: the destruction of values finds uses and drops.* The slots that the explicit form
gives as used are those that the expression, or list of operands, uses,
and the slots it gives as destroyed are those that its explicit form
destroys. So each operation decides its drops as it would by walking its
operands again, and a right-nested chain of operators, such as
$`a\ \mathsf{and}\ (b\ \mathsf{or}\ \ldots)` or $`k + (k + \ldots)`, is made explicit
in time linear in its depth. The proofs are by mutual induction on
expressions and lists of them.
:::

```pins
MojoGrimoire.Elab.droppedIn_withDropsOf 4874657960795735325

MojoGrimoire.Elab.elabExpr_uses 8162165255878037659

MojoGrimoire.Elab.elabOps_uses 1615619215701457683

MojoGrimoire.Elab.elabLate_uses 8987764869510838580

MojoGrimoire.Elab.elabExpr_dropped 9690294213223062764

MojoGrimoire.Elab.elabOps_dropped 12706862732072287816

MojoGrimoire.Elab.elabLate_dropped 885185674220966525
```
