import VersoManual
import MojoGrimoire.Elab.StripRaisedEnds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.StripRaisedEnds`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Ending values early adds only drops: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.stripExpr_endAt MojoGrimoire.Elab.stripExpr_endIn MojoGrimoire.Elab.stripExprs_endInArgs MojoGrimoire.Elab.stripPlace_endInPlace MojoGrimoire.Elab.stripExpr_keepingOld MojoGrimoire.Elab.stripExpr_endBeforeStore
*Lemma: expressions.* Ending values inside an expression changes none of its
operations: with the destructions erased, it is the same expression. The proof
is by mutual induction on expressions, lists of them and places.
:::

:::readable MojoGrimoire.Elab.stripStmt_endStmt MojoGrimoire.Elab.eraseEdges_endStmt MojoGrimoire.Elab.head_endIn MojoGrimoire.Elab.eraseEdges_endBlock
*Lemma: statements and blocks.* The same holds for a statement, and so for a
block. A condition keeps what it stands for: the way of an error, or an
ordinary test.
:::

:::readable MojoGrimoire.Elab.stripBlock_withEdges
*Theorem.* So a body whose ends are found with the ways of errors, and then
moved to the last operation that may raise, erases to the body.
:::

```pins
```
