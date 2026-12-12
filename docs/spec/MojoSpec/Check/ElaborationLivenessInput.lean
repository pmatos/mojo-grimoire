import VersoManual
import MojoGrimoire.Check.ElaborationLivenessInput
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ownership targets of input expressions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.inputPlaceSlots MojoGrimoire.Check.ExpressionLiveness.inputExprSlots MojoGrimoire.Check.ExpressionLiveness.inputOperandSlots
The targets explicitly named by an input expression are its temporary cells and its scheduled destructions. The traversal includes a method receiver, the callee of a call of a value, every operand and the expressions inside every subscript.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.existingPlaceEffects MojoGrimoire.Check.ExpressionLiveness.existingExprEffects MojoGrimoire.Check.ExpressionLiveness.existingOperandEffects
If a slot is absent from the explicit input targets, it is absent from the existing cleanup schedule. It is also absent from the list of temporary fills that an index can arrange to release after its load.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.sourcePlaceSlots_empty MojoGrimoire.Check.ExpressionLiveness.sourceExprSlots_empty MojoGrimoire.Check.ExpressionLiveness.sourceOperandSlots_empty MojoGrimoire.Check.ExpressionLiveness.sourcePlace_ne_tempName
Every place, expression and operand list in the source grammar has an empty list of explicit ownership targets. A source place differs from every generated temporary variable.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.wrapTemp_keeps_source_slot MojoGrimoire.Check.ExpressionLiveness.tempExpr_keeps_source_slot MojoGrimoire.Check.ExpressionLiveness.tempPlace_keeps_source_slot MojoGrimoire.Check.ExpressionLiveness.tempArgs_keeps_source_slot
Naming temporaries in a source expression cannot introduce an ordinary source slot as an explicit target. The same holds for any input that already excludes that slot, including receiver expressions and nested indices. The counter, types and prior declarations in the temporary accumulator may be arbitrary.
:::

:::readable MojoGrimoire.Check.ExpressionLiveness.wrapTemp_keeps_slot MojoGrimoire.Check.ExpressionLiveness.wrapLateGetters_keeps_slot MojoGrimoire.Check.ExpressionLiveness.tempExpr_keeps_slot MojoGrimoire.Check.ExpressionLiveness.tempPlace_keeps_slot MojoGrimoire.Check.ExpressionLiveness.tempArgs_keeps_slot
The same exclusion holds for every place distinct from each generated cell. This includes field or index places at an ordinary root even when the index embeds additional IR.
:::

```pins
MojoGrimoire.Check.ExpressionLiveness.inputPlaceSlots 17110649917174708196

MojoGrimoire.Check.ExpressionLiveness.inputExprSlots 2654110326350135615

MojoGrimoire.Check.ExpressionLiveness.inputOperandSlots 9655120751408528549

MojoGrimoire.Check.ExpressionLiveness.existingPlaceEffects 7220816727008386295

MojoGrimoire.Check.ExpressionLiveness.existingExprEffects 5116002264763043871

MojoGrimoire.Check.ExpressionLiveness.existingOperandEffects 15490210922625282438

MojoGrimoire.Check.ExpressionLiveness.sourcePlaceSlots_empty 3829290933520662402

MojoGrimoire.Check.ExpressionLiveness.sourceExprSlots_empty 16984995098938928307

MojoGrimoire.Check.ExpressionLiveness.sourceOperandSlots_empty 7128463628787208534

MojoGrimoire.Check.ExpressionLiveness.sourcePlace_ne_tempName 8260479967658315191

MojoGrimoire.Check.ExpressionLiveness.wrapTemp_keeps_source_slot 6273299686850496468

MojoGrimoire.Check.ExpressionLiveness.tempExpr_keeps_source_slot 18307530864616962801

MojoGrimoire.Check.ExpressionLiveness.tempPlace_keeps_source_slot 12650477811954058062

MojoGrimoire.Check.ExpressionLiveness.tempArgs_keeps_source_slot 16783748038695775398

MojoGrimoire.Check.ExpressionLiveness.wrapTemp_keeps_slot 18308459450374873208

MojoGrimoire.Check.ExpressionLiveness.tempExpr_keeps_slot 12597265580091731732

MojoGrimoire.Check.ExpressionLiveness.tempPlace_keeps_slot 1732370743742297225

MojoGrimoire.Check.ExpressionLiveness.tempArgs_keeps_slot 11203063331944658337

MojoGrimoire.Check.ExpressionLiveness.wrapLateGetters_keeps_slot 2229487309398703841
```
