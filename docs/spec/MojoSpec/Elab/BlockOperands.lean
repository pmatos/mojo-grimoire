import VersoManual
import MojoGrimoire.Elab.BlockOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Immediate operands" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.BlockPlan.Input MojoGrimoire.Elab.BlockPlan.Input.Correct MojoGrimoire.Elab.BlockPlan.input MojoGrimoire.Elab.BlockPlan.input_correct MojoGrimoire.Elab.BlockPlan.Input.minus MojoGrimoire.Elab.BlockPlan.Input.Correct.minus_eq
A continuation can answer whether a given slot is live or supply
the ordered list of live slots. Removing the live slots from a
group needs just the membership answers.
:::

:::readable MojoGrimoire.Elab.BlockPlan.ends MojoGrimoire.Elab.BlockPlan.ends_eq
*Theorem.* For an operation, the values dying at the load are
the owned values read by value for the last time and never read
by reference there. Those last read by reference die afterwards,
in destruction order. A value that dies with its enclosing value
has no separate release in that group.
:::

:::readable MojoGrimoire.Elab.BlockPlan.path MojoGrimoire.Elab.BlockPlan.path_eq MojoGrimoire.Elab.BlockPlan.leaf MojoGrimoire.Elab.BlockPlan.leaf_eq MojoGrimoire.Elab.BlockPlan.leaf_print MojoGrimoire.Elab.BlockPlan.leaf_flags
A path of fields and transfers without a subscript or dereference
needs no further evaluation to locate it. Reading such a place,
transferring it, or reading a scalar constant or function name
introduces no nested destruction. The live continuation does not
affect that operand.
:::

:::readable MojoGrimoire.Elab.BlockPlan.operand MojoGrimoire.Elab.BlockPlan.operand_eq MojoGrimoire.Elab.BlockPlan.compared MojoGrimoire.Elab.BlockPlan.compared_eq
*Theorem.* When a place read by value may designate several slots,
the owned occurrences are selected in destruction order. A transfer
uses its own location rule. The resulting operands agree in order
and mode with the direct uses.
:::

:::readable MojoGrimoire.Elab.BlockPlan.binary MojoGrimoire.Elab.BlockPlan.binary_eq MojoGrimoire.Elab.BlockPlan.backs_eq MojoGrimoire.Elab.BlockPlan.immediate_eq MojoGrimoire.Elab.BlockPlan.call MojoGrimoire.Elab.BlockPlan.call_eq
*Theorem.* An operation on two immediate operands that evaluates
both can use the two release groups directly. The same holds for
a call with immediate arguments. No such argument needs a getter
to write it back. The argument order, transfers and releases
associated with copies follow the ordinary call rule.
:::

:::readable MojoGrimoire.Elab.BlockPlan.value MojoGrimoire.Elab.BlockPlan.value_eq
*Theorem.* Together with the ordinary rules for other expressions
these give exactly the same expression, uses, releases and transfers
for every continuation.
:::

```pins
MojoGrimoire.Elab.BlockPlan.Input 17231550521232138464

MojoGrimoire.Elab.BlockPlan.Input.Correct 16091019528571423593

MojoGrimoire.Elab.BlockPlan.input 9130564307579684384

MojoGrimoire.Elab.BlockPlan.input_correct 1787626792294851459

MojoGrimoire.Elab.BlockPlan.Input.minus 6806529491437446687

MojoGrimoire.Elab.BlockPlan.Input.Correct.minus_eq 12057824787708420531

MojoGrimoire.Elab.BlockPlan.ends 17716417482908425982

MojoGrimoire.Elab.BlockPlan.ends_eq 10762489594881369578

MojoGrimoire.Elab.BlockPlan.path 15944587060425259614

MojoGrimoire.Elab.BlockPlan.path_eq 13352440772154349600

MojoGrimoire.Elab.BlockPlan.leaf 5880302209118577437

MojoGrimoire.Elab.BlockPlan.leaf_eq 9668191925646328120

MojoGrimoire.Elab.BlockPlan.leaf_print 10549505149736901492

MojoGrimoire.Elab.BlockPlan.leaf_flags 17763676074010278771

MojoGrimoire.Elab.BlockPlan.operand 7347787473501892703

MojoGrimoire.Elab.BlockPlan.operand_eq 14404004515309171639

MojoGrimoire.Elab.BlockPlan.compared 4394598120239020243

MojoGrimoire.Elab.BlockPlan.compared_eq 534351560072943587

MojoGrimoire.Elab.BlockPlan.binary 14104994484039253369

MojoGrimoire.Elab.BlockPlan.binary_eq 7084105244425700600

MojoGrimoire.Elab.BlockPlan.backs_eq 9692227520294402802

MojoGrimoire.Elab.BlockPlan.immediate_eq 16975536130753441178

MojoGrimoire.Elab.BlockPlan.call 11609185246156616255

MojoGrimoire.Elab.BlockPlan.call_eq 13929275294420256258

MojoGrimoire.Elab.BlockPlan.value 175341652544517883

MojoGrimoire.Elab.BlockPlan.value_eq 17354628898238739700
```
