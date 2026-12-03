import VersoManual
import MojoGrimoire.Check.ElaborationLiveness
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Keeping slots live across expressions" =>

:::moduleDocs (fingerprint := "771327659252394476")
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.live_union_left MojoGrimoire.Check.ExpressionLiveness.absent_diff_of_absent MojoGrimoire.Check.ExpressionLiveness.opDrops_keeps (fingerprint := "11447408320335032111")
Joining more live slots to an existing list keeps all entries of the original list. A slot needed after an operation is present while its operands are evaluated and is absent from its pre-operation and post-operation destruction lists.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.withDropsOf_keeps MojoGrimoire.Check.ExpressionLiveness.opAt_keeps (fingerprint := "7776949570531168318")
Wrapping an operation with cleanup preserves a live slot when its operands and cleanup lists already preserve it. Splitting the post-operation cleanup between parameters and temporaries also preserves it.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.elabExpr_keeps MojoGrimoire.Check.ExpressionLiveness.elabOps_keeps MojoGrimoire.Check.ExpressionLiveness.elabLate_keeps MojoGrimoire.Check.ExpressionLiveness.elabPlace_keeps (fingerprint := "7498558533023353311")
Across any expression, operand list, deferred getter or subscript, elaboration excludes a live slot from all scheduled destruction when the input has no explicit ownership operation targeting that slot. This includes both paths through a logical operator, cleanup in the index of a method receiver and the cleanup retained until an integer assignment finishes.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.sourceExpr_keeps_live_slot (fingerprint := "8911217323777658713")
For any source expression, the temporary-naming pass followed by lifetime elaboration produces no cleanup target equal to an ordinary source place in the expression’s live list. The theorem uses the same complete cleanup traversal as the executable checker. The slot identity in the live list comes from the elaborator’s storage representation, including its separate receiver-field slots in destructors. There is no checker-acceptance premise.
:::
