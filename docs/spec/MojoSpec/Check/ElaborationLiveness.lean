import VersoManual
import MojoGrimoire.Check.ElaborationLiveness
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Keeping slots live across expressions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.live_union_left MojoGrimoire.Check.ExpressionLiveness.absent_diff_of_absent MojoGrimoire.Check.ExpressionLiveness.opDrops_keeps
Joining more live slots to an existing list keeps all entries of the original list. A slot needed after an operation is present while its operands are evaluated and is absent from its pre-operation and post-operation destruction lists.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.withDropsOf_keeps MojoGrimoire.Check.ExpressionLiveness.opAt_keeps
Wrapping an operation with cleanup preserves a live slot when its operands and cleanup lists already preserve it. Splitting the post-operation cleanup between parameters and temporaries also preserves it.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.elabExpr_keeps MojoGrimoire.Check.ExpressionLiveness.elabOps_keeps MojoGrimoire.Check.ExpressionLiveness.elabLate_keeps MojoGrimoire.Check.ExpressionLiveness.elabPlace_keeps
Across any expression, operand list, deferred getter, literal built late or subscript, making ownership explicit excludes a live slot from all scheduled destruction when the input has no explicit ownership operation targeting that slot. This includes both paths through a logical operator, cleanup in the index of a method receiver and the cleanup retained until an integer assignment finishes.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.sourceExpr_keeps_live_slot
For any source expression, naming its temporaries and then making ownership explicit produces no cleanup target equal to an ordinary source place in the expression’s live list. The statement covers every cleanup that the explicit form schedules. The live list identifies each slot by its storage, including the separate receiver-field slots in destructors. The statement does not assume that the program is valid.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.Protected MojoGrimoire.Check.ExpressionLiveness.protected_union_left MojoGrimoire.Check.ExpressionLiveness.opDrops_protects MojoGrimoire.Check.ExpressionLiveness.elabExpr_protects MojoGrimoire.Check.ExpressionLiveness.elabOps_protects MojoGrimoire.Check.ExpressionLiveness.elabLate_protects MojoGrimoire.Check.ExpressionLiveness.elabPlace_protects MojoGrimoire.Check.ExpressionLiveness.exprDrops_withDropsOf MojoGrimoire.Check.ExpressionLiveness.mem_exprDrops_indexExpr MojoGrimoire.Check.ExpressionLiveness.exprDrops_indexExpr
Existing input ownership operations aside, cleanup can only target an owned slot that is dead afterward. Releases passed in for copies must respect the same restrictions. In a subscript’s narrower ownership context, additional eligible slots come from the temporary cells in its operand. This statement combines both restrictions throughout the complete expression tree.
:::

```pins
MojoGrimoire.Check.ExpressionLiveness.live_union_left 3920577270876348454

MojoGrimoire.Check.ExpressionLiveness.absent_diff_of_absent 15734101370786695584

MojoGrimoire.Check.ExpressionLiveness.opDrops_keeps 10182620812378806325

MojoGrimoire.Check.ExpressionLiveness.withDropsOf_keeps 17965792786760296368

MojoGrimoire.Check.ExpressionLiveness.opAt_keeps 9972840868106663621

MojoGrimoire.Check.ExpressionLiveness.elabExpr_keeps 16177670532584491930

MojoGrimoire.Check.ExpressionLiveness.elabOps_keeps 5808933628470570834

MojoGrimoire.Check.ExpressionLiveness.elabLate_keeps 16095520520478386508

MojoGrimoire.Check.ExpressionLiveness.elabPlace_keeps 8028646202698131418

MojoGrimoire.Check.ExpressionLiveness.sourceExpr_keeps_live_slot 8911217323777658713

MojoGrimoire.Check.ExpressionLiveness.Protected 9057310438688738650

MojoGrimoire.Check.ExpressionLiveness.protected_union_left 7583769504940750282

MojoGrimoire.Check.ExpressionLiveness.opDrops_protects 13006716001126822090

MojoGrimoire.Check.ExpressionLiveness.elabExpr_protects 15776866955635002920

MojoGrimoire.Check.ExpressionLiveness.elabOps_protects 17409045407217186801

MojoGrimoire.Check.ExpressionLiveness.elabLate_protects 11094260887857483540

MojoGrimoire.Check.ExpressionLiveness.elabPlace_protects 14785711768863138983

MojoGrimoire.Check.ExpressionLiveness.exprDrops_withDropsOf 14628268632115836009

MojoGrimoire.Check.ExpressionLiveness.mem_exprDrops_indexExpr 11132834972302462426

MojoGrimoire.Check.ExpressionLiveness.exprDrops_indexExpr 163903435442534100
```
