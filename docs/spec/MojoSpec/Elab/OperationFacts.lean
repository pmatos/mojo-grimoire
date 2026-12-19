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

The destruction of values returns, with each explicit expression or place,
facts about the input that it collects from those of the operands. These
lemmas say that the used and destroyed slots are those that walking the
whole input would give.

:::readable MojoGrimoire.Elab.droppedIn_withDropsOf
*Lemma.* An operation that the destruction of values wraps destroys what its wrapper
names, then what its operands destroy.
:::

:::readable MojoGrimoire.Elab.elabExpr_uses MojoGrimoire.Elab.elabOps_uses MojoGrimoire.Elab.elabLate_uses MojoGrimoire.Elab.elabWrapped_uses MojoGrimoire.Elab.elabExpr_dropped MojoGrimoire.Elab.elabOps_dropped MojoGrimoire.Elab.elabLate_dropped MojoGrimoire.Elab.elabWrapped_dropped MojoGrimoire.Elab.elabPlaceSum_uses MojoGrimoire.Elab.elabPlaceSum_dropped
*Lemma: the destruction of values finds uses and drops.* The slots that the explicit form
gives as used are those that the expression, list of operands or place
uses, in the same order. It gives a slot as destroyed exactly when its
explicit form destroys it. So each operation decides its drops as it would by walking its
operands again, and a right-nested chain of operators, such as
$`a\ \mathsf{and}\ (b\ \mathsf{or}\ \ldots)` or $`k + (k + \ldots)`, is made explicit
in time linear in its depth, and so is a chain of indices. The proofs are
by mutual induction on expressions, lists of them and places.
:::

:::readable MojoGrimoire.Elab.mem_union_iff MojoGrimoire.Elab.mem_exprDrops MojoGrimoire.Elab.mem_exprsDrops MojoGrimoire.Elab.mem_exprDrops_indexWrap
*Lemma: which slots are destroyed.* A slot is in a union when it is in either
list. An explicit expression lists the same drops whether each operation's
operands come first or last, and an explicit index destroys what its
expression does, the releases of its own read, and the outstanding ones
where its wrapper holds them.
:::

```pins
MojoGrimoire.Elab.droppedIn_withDropsOf 4874657960795735325

MojoGrimoire.Elab.elabExpr_uses 8162165255878037659

MojoGrimoire.Elab.elabOps_uses 9875364010693734962

MojoGrimoire.Elab.elabLate_uses 6987199683355270967

MojoGrimoire.Elab.elabExpr_dropped 17754100770352171336

MojoGrimoire.Elab.elabOps_dropped 13005300238151263123

MojoGrimoire.Elab.elabLate_dropped 8221803393515477897

MojoGrimoire.Elab.mem_union_iff 11758886168019542763

MojoGrimoire.Elab.mem_exprDrops 5263700120390472737

MojoGrimoire.Elab.mem_exprsDrops 16901470505232412123

MojoGrimoire.Elab.mem_exprDrops_indexWrap 4863060621938947561

MojoGrimoire.Elab.elabPlaceSum_uses 17311407580913756167

MojoGrimoire.Elab.elabPlaceSum_dropped 11371177913447762107

MojoGrimoire.Elab.elabWrapped_uses 12606286900325279726

MojoGrimoire.Elab.elabWrapped_dropped 15246069273475127468
```
