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

:::readable MojoGrimoire.Check.checkArgs_nil MojoGrimoire.Check.checkArgs_short MojoGrimoire.Check.checkArgs_long MojoGrimoire.Check.checkArgs_cons
Validation takes arguments and parameters in pairs from the front. It succeeds only if both lists end together. Its record of the places read follows the same order.
:::

:::readable MojoGrimoire.Check.callOrder_eq MojoGrimoire.Check.finishCall_eq MojoGrimoire.Check.recheckArgs_eq MojoGrimoire.Check.finishGetterLoads_clean MojoGrimoire.Check.instCall_run MojoGrimoire.Check.refResult_none
A call checks its arity once its arguments are typed, then checks its arguments, then requires the locations it passes exclusive. Once they are checked it reads them again, loads its getters' arguments, checks the drops of a literal argument, takes the places its `var` arguments transfer, records the places it changes and the body it instantiates, and gives its result: the signature's result when it has no origin. Arguments with no cleanup of a getter load nothing more, and outside instantiation nothing is recorded.
:::

:::readable MojoGrimoire.Check.lenCall_eq
`len` of one argument types it, then checks and reads it, and gives an `Int` when its type fits; of another number of arguments it rejects.
A fitting argument must still be readable if it points into a consumed `var` argument.
:::

:::readable MojoGrimoire.Check.checkExprAs_int MojoGrimoire.Check.checkExprAs_bool MojoGrimoire.Check.checkExprAs_place MojoGrimoire.Check.checkExprAs_unary_modes MojoGrimoire.Check.checkExprAs_binary_modes MojoGrimoire.Check.checkExprAs_call_modes MojoGrimoire.Check.checkExprAs_call
A literal has its type; a place is checked by its indices, then read by reference or copied; a call resolves its callee's signature, a subscript's once its receiver is typed, and is checked by it, or as the standard library's `len`, or as its `print`, a value of type $`\mathsf{None}`. An undeclared callee is `unknownVariable`. A call that no declaration of its overloaded name fits, or that two fit equally well, is rejected once its arguments are typed. Whether a getter is used and which place a value is assigned to does not change the check of a literal, a place, an operator, or a call that reads no getter late.
:::

:::readable MojoGrimoire.Check.checkPrintArg_place MojoGrimoire.Check.checkPrintArg_value MojoGrimoire.Check.printable_int MojoGrimoire.Check.printable_bool MojoGrimoire.Check.printable_none
`print` reads a place by reference, and checks any other value but a string by reference; it writes an `Int` and a `Bool`, and not `None`.
:::

:::readable MojoGrimoire.Check.checkConstructed_value MojoGrimoire.Check.checkConstructed_call
A value other than a call, method invocation, list initialization or direct transfer changes nothing that the assigned place could alias. The same holds for a call whose result is built separately from the assigned place.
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

MojoGrimoire.Check.checkArgs_nil 15228493291418623997

MojoGrimoire.Check.checkArgs_short 5831051853302699515

MojoGrimoire.Check.checkArgs_long 15532462028658474497

MojoGrimoire.Check.checkArgs_cons 7567554735307568458

MojoGrimoire.Check.callOrder_eq 17082979603312511474

MojoGrimoire.Check.finishCall_eq 11531629318890234511

MojoGrimoire.Check.recheckArgs_eq 416224592644495758

MojoGrimoire.Check.finishGetterLoads_clean 13781852384186716825

MojoGrimoire.Check.instCall_run 109450203157484531

MojoGrimoire.Check.refResult_none 13915021360614457217

MojoGrimoire.Check.lenCall_eq 16211887484112348193

MojoGrimoire.Check.checkExprAs_int 16726681235337965120

MojoGrimoire.Check.checkExprAs_bool 10435466091605258849

MojoGrimoire.Check.checkExprAs_place 11685180254196845376

MojoGrimoire.Check.checkExprAs_unary_modes 4604867308328594049

MojoGrimoire.Check.checkExprAs_binary_modes 13614496413798150952

MojoGrimoire.Check.checkExprAs_call_modes 1385317397394428712

MojoGrimoire.Check.checkExprAs_call 8034167958425053392

MojoGrimoire.Check.checkPrintArg_place 2067713117546578376

MojoGrimoire.Check.checkPrintArg_value 17541738783842088615

MojoGrimoire.Check.printable_int 2545004211448544604

MojoGrimoire.Check.printable_bool 1058810317784533257

MojoGrimoire.Check.printable_none 3226207720921763026

MojoGrimoire.Check.checkConstructed_value 10970093818071824440

MojoGrimoire.Check.checkConstructed_call 850021240236432182

MojoGrimoire.Check.lackingTy_candidate_binary 2986618110057196449

MojoGrimoire.Check.lackingTy_candidate_other 8261313015140054966

MojoGrimoire.Check.formTy_invert 10600010270167847665
```
