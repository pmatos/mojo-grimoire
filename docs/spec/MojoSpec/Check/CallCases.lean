import VersoManual
import MojoGrimoire.Check.CallCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with a call and an expression, case by case" =>

:::moduleDocs (fingerprint := "828496100583542213")
:::

Validation checks a call in an order: the types of its arguments, its arity and the exclusivity of the locations it passes, then, once its arguments are checked, what it reads again, the getters it loads, the places it changes, and its result. It checks each form of expression by its own rule. Each fact below states one case.

:::readable MojoGrimoire.Check.paramState_name MojoGrimoire.Check.paramState_ty MojoGrimoire.Check.paramState_read (fingerprint := "10353888457814310107")
A parameter becomes a variable of its name and type; a `read` one may not change.
:::

:::readable MojoGrimoire.Check.formTy_int MojoGrimoire.Check.formTy_bool MojoGrimoire.Check.formTy_place MojoGrimoire.Check.formTy_call MojoGrimoire.Check.formTy_unary MojoGrimoire.Check.formTy_binary (fingerprint := "16098937513564447758")
The type of an operand found from its form is a literal's type, a place's type, the result of a call's signature unless a variable hides its callee, or an operator's result.
:::

:::readable MojoGrimoire.Check.callOrder_eq MojoGrimoire.Check.finishCall_eq MojoGrimoire.Check.recheckArgs_eq MojoGrimoire.Check.finishGetterLoads_clean MojoGrimoire.Check.instCall_run MojoGrimoire.Check.refResult_none (fingerprint := "5329247890495457485")
A call types its arguments first, then checks them with its arity, copies last, then requires the locations it passes exclusive. Once they are checked it reads them again, loads its getters' arguments, records the places it changes and the body it instantiates, and gives its result: the signature's result when it has no origin. Arguments with no cleanup of a getter load nothing more, and outside instantiation nothing is recorded.
:::

:::readable MojoGrimoire.Check.lenCall_eq (fingerprint := "6276077945954353986")
`len` of one argument types it, then checks and reads it, and gives an `Int` when its type fits; of another number of arguments it rejects.
:::

:::readable MojoGrimoire.Check.checkExprAs_int MojoGrimoire.Check.checkExprAs_bool MojoGrimoire.Check.checkExprAs_place MojoGrimoire.Check.checkExprAs_unary_modes MojoGrimoire.Check.checkExprAs_binary_modes MojoGrimoire.Check.checkExprAs_call_modes MojoGrimoire.Check.checkExprAs_call (fingerprint := "15001284618927305421")
A literal has its type; a place is checked by its indices, then read by reference or copied; a call is checked by its signature, or as the standard library's `len`, or as its `print`, a value of type $`\mathsf{None}`. Whether a getter is used and which place a value is assigned to does not change the check of a literal, a place, an operator, or a call that reads no getter late.
:::

:::readable MojoGrimoire.Check.checkPrintArg_place MojoGrimoire.Check.checkPrintArg_value MojoGrimoire.Check.printable_int MojoGrimoire.Check.printable_bool MojoGrimoire.Check.printable_none (fingerprint := "3893625419050238257")
`print` reads a place by reference, and checks any other value but a string by reference; it writes an `Int` and a `Bool`, and not `None`.
:::

:::readable MojoGrimoire.Check.printArg_str MojoGrimoire.Check.printArg_value (fingerprint := "12995666003906097423")
An argument of `print` used as a value is a string literal, which it writes as it is, or any other expression, checked by reference, which must be a type that `print` can write.
:::

:::readable MojoGrimoire.Check.checkConstructed_value MojoGrimoire.Check.checkConstructed_call (fingerprint := "6394600306196095881")
A value that no call or method builds in place, and a call whose result is passed by value, change nothing that the assigned place could alias.
:::

:::readable MojoGrimoire.Check.placeDrops_var MojoGrimoire.Check.placeDrops_field MojoGrimoire.Check.exprDrops_int MojoGrimoire.Check.exprDrops_bool MojoGrimoire.Check.exprDrops_place MojoGrimoire.Check.exprDrops_call MojoGrimoire.Check.exprDrops_unary MojoGrimoire.Check.exprDrops_binary MojoGrimoire.Check.exprsDrops_nil MojoGrimoire.Check.exprsDrops_cons MojoGrimoire.Check.getterHasCleanup_call MojoGrimoire.Check.getterHasCleanup_int MojoGrimoire.Check.getterHasCleanup_bool MojoGrimoire.Check.getterHasCleanup_place MojoGrimoire.Check.getterHasCleanup_unary MojoGrimoire.Check.getterHasCleanup_binary MojoGrimoire.Check.gettersHaveCleanup_nil MojoGrimoire.Check.gettersHaveCleanup_cons (fingerprint := "15726602016506498446")
A variable, a field of a place, a literal and the forms built from them hold the destructions of their parts. A call has cleanup until its getter is called only when it reads a getter late, and a literal, a place and an operator have none.
:::

:::readable MojoGrimoire.Check.lackingTy_candidate_binary MojoGrimoire.Check.lackingTy_candidate_other (fingerprint := "3807651659291083864")
An `and` or an `or` may give a type that lacks `__bool__` only when both of its operands may, the one that is no nested test asked first. Any other binary operation, and any other expression but one with destructions, may when its form gives such a type.
:::
