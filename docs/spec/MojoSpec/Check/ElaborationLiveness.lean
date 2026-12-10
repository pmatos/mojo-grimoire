import VersoManual
import MojoGrimoire.Check.ElaborationLiveness
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Keeping slots live across expressions" =>

:::moduleDocs (fingerprint := "13858035775024285611")
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.live_union_left MojoGrimoire.Check.ExpressionLiveness.absent_diff_of_absent MojoGrimoire.Check.ExpressionLiveness.opDrops_keeps (fingerprint := "11447408320335032111")
Joining more live slots to an existing list keeps all entries of the original list. A slot needed after an operation is present while its operands are evaluated and is absent from its pre-operation and post-operation destruction lists.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.withDropsOf_keeps MojoGrimoire.Check.ExpressionLiveness.opAt_keeps (fingerprint := "7776949570531168318")
Wrapping an operation with cleanup preserves a live slot when its operands and cleanup lists already preserve it. Splitting the post-operation cleanup between parameters and temporaries also preserves it.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.elabExpr_keeps MojoGrimoire.Check.ExpressionLiveness.elabOps_keeps MojoGrimoire.Check.ExpressionLiveness.elabLate_keeps MojoGrimoire.Check.ExpressionLiveness.elabPlace_keeps (fingerprint := "7498558533023353311")
Across any expression, operand list, deferred getter, literal built late or subscript, making ownership explicit excludes a live slot from all scheduled destruction when the input has no explicit ownership operation targeting that slot. This includes both paths through a logical operator, cleanup in the index of a method receiver and the cleanup retained until an integer assignment finishes.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.sourceExpr_keeps_live_slot (fingerprint := "8911217323777658713")
For any source expression, naming its temporaries and then making ownership explicit produces no cleanup target equal to an ordinary source place in the expression’s live list. The statement covers every cleanup that the explicit form schedules. The live list identifies each slot by its storage, including the separate receiver-field slots in destructors. The statement does not assume that the program is valid.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.Protected MojoGrimoire.Check.ExpressionLiveness.protected_union_left MojoGrimoire.Check.ExpressionLiveness.opDrops_protects MojoGrimoire.Check.ExpressionLiveness.elabExpr_protects MojoGrimoire.Check.ExpressionLiveness.elabOps_protects MojoGrimoire.Check.ExpressionLiveness.elabLate_protects MojoGrimoire.Check.ExpressionLiveness.elabPlace_protects MojoGrimoire.Check.ExpressionLiveness.exprDrops_withDropsOf MojoGrimoire.Check.ExpressionLiveness.mem_exprDrops_indexExpr MojoGrimoire.Check.ExpressionLiveness.exprDrops_indexExpr (fingerprint := "9301553278179522320")
Existing input ownership operations aside, cleanup can only target an owned slot that is dead afterward. In a subscript’s narrower ownership context, additional eligible slots come from the temporary cells in its operand. This statement combines both restrictions throughout the complete expression tree.
:::
