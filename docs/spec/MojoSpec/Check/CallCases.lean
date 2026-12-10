import VersoManual
import MojoGrimoire.Check.CallCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with a call and an expression, case by case" =>

:::moduleDocs
:::

Validation checks a call in an order: the types of its arguments, its arity and the exclusivity of the locations it passes, then, once its arguments are checked, what it reads again, the getters it loads, the places its `var` arguments transfer, the places it changes, and its result. It checks each form of expression by its own rule. Each fact below states one case.

:::readable MojoGrimoire.Check.paramState_name MojoGrimoire.Check.paramState_ty MojoGrimoire.Check.paramState_read
A parameter becomes a variable of its name and type; a `read` one may not change.
:::

:::readable MojoGrimoire.Check.formTy_int MojoGrimoire.Check.formTy_bool MojoGrimoire.Check.formTy_place MojoGrimoire.Check.formTy_call MojoGrimoire.Check.formTy_invert MojoGrimoire.Check.formTy_unary MojoGrimoire.Check.formTy_binary
The type of an operand found from its form is a literal's type, a place's type, the result of a call's signature unless a variable hides its callee, or an operator's result.
:::

:::readable MojoGrimoire.Check.callOrder_eq MojoGrimoire.Check.finishCall_eq MojoGrimoire.Check.recheckArgs_eq MojoGrimoire.Check.finishGetterLoads_clean MojoGrimoire.Check.instCall_run MojoGrimoire.Check.refResult_none
A call checks its arity once its arguments are typed, then checks its arguments, then requires the locations it passes exclusive. Once they are checked it reads them again, loads its getters' arguments, checks the drops of a literal argument, takes the places its `var` arguments transfer, records the places it changes and the body it instantiates, and gives its result: the signature's result when it has no origin. Arguments with no cleanup of a getter load nothing more, and outside instantiation nothing is recorded.
:::

:::readable MojoGrimoire.Check.lenCall_eq
`len` of one argument types it, then checks and reads it, and gives an `Int` when its type fits; of another number of arguments it rejects.
:::

:::readable MojoGrimoire.Check.checkExprAs_int MojoGrimoire.Check.checkExprAs_bool MojoGrimoire.Check.checkExprAs_place MojoGrimoire.Check.checkExprAs_unary_modes MojoGrimoire.Check.checkExprAs_binary_modes MojoGrimoire.Check.checkExprAs_call_modes MojoGrimoire.Check.checkExprAs_call
A literal has its type; a place is checked by its indices, then read by reference or copied; a call resolves its callee's signature, a subscript's once its receiver is typed, and is checked by it, or as the standard library's `len`, or as its `print`, a value of type $`\mathsf{None}`; a call that no declaration of its overloaded name fits, or that two fit equally well, is rejected once its arguments are typed. Whether a getter is used and which place a value is assigned to does not change the check of a literal, a place, an operator, or a call that reads no getter late.
:::

:::readable MojoGrimoire.Check.checkPrintArg_place MojoGrimoire.Check.checkPrintArg_value MojoGrimoire.Check.printable_int MojoGrimoire.Check.printable_bool MojoGrimoire.Check.printable_none
`print` reads a place by reference, and checks any other value but a string by reference; it writes an `Int` and a `Bool`, and not `None`.
:::

:::readable MojoGrimoire.Check.checkConstructed_value MojoGrimoire.Check.checkConstructed_call
A value that no call or method builds in place, and a call whose result is passed by value, change nothing that the assigned place could alias.
:::

:::readable MojoGrimoire.Check.placeDrops_var MojoGrimoire.Check.placeDrops_field MojoGrimoire.Check.placeDrops_index MojoGrimoire.Check.exprDrops_int MojoGrimoire.Check.exprDrops_bool MojoGrimoire.Check.exprDrops_place MojoGrimoire.Check.exprDrops_call MojoGrimoire.Check.exprDrops_unary MojoGrimoire.Check.exprDrops_binary MojoGrimoire.Check.exprsDrops_nil MojoGrimoire.Check.exprsDrops_cons MojoGrimoire.Check.getterHasCleanup_call MojoGrimoire.Check.getterHasCleanup_int MojoGrimoire.Check.getterHasCleanup_bool MojoGrimoire.Check.getterHasCleanup_place MojoGrimoire.Check.getterHasCleanup_unary MojoGrimoire.Check.getterHasCleanup_binary MojoGrimoire.Check.gettersHaveCleanup_nil MojoGrimoire.Check.gettersHaveCleanup_cons
A variable, a field of a place, a literal and the forms built from them hold the destructions of their parts. A call has cleanup until its getter is called only when it reads a getter late, and a literal, a place and an operator have none.
:::

:::readable MojoGrimoire.Check.lackingTy_candidate_binary MojoGrimoire.Check.lackingTy_candidate_other
An `and` or an `or` may give a type that lacks `__bool__` only when both of its operands may, the one that is no nested test asked first. Any other binary operation, and any other expression but one with destructions, may when its form gives such a type.
:::

```pins
MojoGrimoire.Check.paramState_name 9675910521382156239

MojoGrimoire.Check.paramState_ty 4150856820151132378

MojoGrimoire.Check.paramState_read 6957604645437268914

MojoGrimoire.Check.formTy_int 13685516690072633281

MojoGrimoire.Check.formTy_bool 12961821128527998662

MojoGrimoire.Check.formTy_place 17302436547365552810

MojoGrimoire.Check.formTy_call 3799084662987673903

MojoGrimoire.Check.formTy_unary 16805100613146263988

MojoGrimoire.Check.formTy_binary 3593058225758164664

MojoGrimoire.Check.callOrder_eq 17082979603312511474

MojoGrimoire.Check.finishCall_eq 11531629318890234511

MojoGrimoire.Check.recheckArgs_eq 416224592644495758

MojoGrimoire.Check.finishGetterLoads_clean 13781852384186716825

MojoGrimoire.Check.instCall_run 109450203157484531

MojoGrimoire.Check.refResult_none 13915021360614457217

MojoGrimoire.Check.lenCall_eq 17495602488809417981

MojoGrimoire.Check.checkExprAs_int 16726681235337965120

MojoGrimoire.Check.checkExprAs_bool 10435466091605258849

MojoGrimoire.Check.checkExprAs_place 11685180254196845376

MojoGrimoire.Check.checkExprAs_unary_modes 4604867308328594049

MojoGrimoire.Check.checkExprAs_binary_modes 13614496413798150952

MojoGrimoire.Check.checkExprAs_call_modes 1385317397394428712

MojoGrimoire.Check.checkExprAs_call 12836186385902994967

MojoGrimoire.Check.checkPrintArg_place 2067713117546578376

MojoGrimoire.Check.checkPrintArg_value 17541738783842088615

MojoGrimoire.Check.printable_int 2545004211448544604

MojoGrimoire.Check.printable_bool 1058810317784533257

MojoGrimoire.Check.printable_none 3226207720921763026

MojoGrimoire.Check.checkConstructed_value 16058059619982901756

MojoGrimoire.Check.checkConstructed_call 850021240236432182

MojoGrimoire.Check.placeDrops_var 13926137944496030823

MojoGrimoire.Check.placeDrops_field 3634059848531003586

MojoGrimoire.Check.placeDrops_index 169154988182970548

MojoGrimoire.Check.exprDrops_int 6663878812533335638

MojoGrimoire.Check.exprDrops_bool 7674228895441179636

MojoGrimoire.Check.exprDrops_place 13196089684253244244

MojoGrimoire.Check.exprDrops_call 2022819187440850572

MojoGrimoire.Check.exprDrops_unary 6963587975490430365

MojoGrimoire.Check.exprDrops_binary 12259451043295465526

MojoGrimoire.Check.exprsDrops_nil 13867889321855900269

MojoGrimoire.Check.exprsDrops_cons 8970500751230289434

MojoGrimoire.Check.getterHasCleanup_call 1767973907658587156

MojoGrimoire.Check.getterHasCleanup_int 8302791817849958298

MojoGrimoire.Check.getterHasCleanup_bool 13695360499618572464

MojoGrimoire.Check.getterHasCleanup_place 10410832934245147730

MojoGrimoire.Check.getterHasCleanup_unary 15490681279281313874

MojoGrimoire.Check.getterHasCleanup_binary 6161103673807886294

MojoGrimoire.Check.gettersHaveCleanup_nil 8586772862250352903

MojoGrimoire.Check.gettersHaveCleanup_cons 10181874745792994473

MojoGrimoire.Check.lackingTy_candidate_binary 2986618110057196449

MojoGrimoire.Check.lackingTy_candidate_other 8261313015140054966

MojoGrimoire.Check.formTy_invert 10600010270167847665
```
