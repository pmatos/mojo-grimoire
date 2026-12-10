import VersoManual
import MojoGrimoire.Check.ElaborationLivenessInput
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ownership targets of input expressions" =>

:::moduleDocs (fingerprint := "6232993574281386235")
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.inputPlaceSlots MojoGrimoire.Check.ExpressionLiveness.inputExprSlots MojoGrimoire.Check.ExpressionLiveness.inputOperandSlots (fingerprint := "13826818002861810289")
The targets explicitly named by an input expression are its temporary cells and its scheduled destructions. The traversal includes a method receiver, every operand and the expressions inside every subscript.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.existingPlaceEffects MojoGrimoire.Check.ExpressionLiveness.existingExprEffects MojoGrimoire.Check.ExpressionLiveness.existingOperandEffects (fingerprint := "5679013052674044382")
If a slot is absent from the explicit input targets, it is absent from the existing cleanup schedule. It is also absent from the list of temporary fills that an index can arrange to release after its load.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.sourcePlaceSlots_empty MojoGrimoire.Check.ExpressionLiveness.sourceExprSlots_empty MojoGrimoire.Check.ExpressionLiveness.sourceOperandSlots_empty MojoGrimoire.Check.ExpressionLiveness.sourcePlace_ne_tempName (fingerprint := "3259176980807954479")
Every place, expression and operand list in the source grammar has an empty list of explicit ownership targets. A source place differs from every generated temporary variable.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.wrapTemp_keeps_source_slot MojoGrimoire.Check.ExpressionLiveness.tempExpr_keeps_source_slot MojoGrimoire.Check.ExpressionLiveness.tempPlace_keeps_source_slot MojoGrimoire.Check.ExpressionLiveness.tempArgs_keeps_source_slot (fingerprint := "5526767331024782626")
Naming temporaries in a source expression cannot introduce an ordinary source slot as an explicit target. The same holds for any input that already excludes that slot, including receiver expressions and nested indices. The counter, types and prior declarations in the temporary accumulator may be arbitrary.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.wrapTemp_keeps_slot MojoGrimoire.Check.ExpressionLiveness.wrapLateGetters_keeps_slot MojoGrimoire.Check.ExpressionLiveness.tempExpr_keeps_slot MojoGrimoire.Check.ExpressionLiveness.tempPlace_keeps_slot MojoGrimoire.Check.ExpressionLiveness.tempArgs_keeps_slot (fingerprint := "18194423418683546341")
The same exclusion holds for every place distinct from each generated cell. This includes field or index places at an ordinary root even when the index embeds additional IR.
:::
