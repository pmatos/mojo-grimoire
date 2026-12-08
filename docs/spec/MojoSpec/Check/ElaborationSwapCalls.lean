import VersoManual
import MojoGrimoire.Check.ElaborationSwapCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls under the declarations of the explicit form" =>

:::moduleDocs (fingerprint := "15887738619503882961")
:::

:::readable MojoGrimoire.Check.SwapPreservation.refResult_eq MojoGrimoire.Check.SwapPreservation.returnsRef_eq MojoGrimoire.Check.SwapPreservation.rejectIntElem_eq MojoGrimoire.Check.SwapPreservation.calleeBody_eq MojoGrimoire.Check.SwapPreservation.instCall_eq MojoGrimoire.Check.SwapPreservation.rejectIntElemArg_eq MojoGrimoire.Check.SwapPreservation.passPlace_eq MojoGrimoire.Check.SwapPreservation.typeFirst_eq MojoGrimoire.Check.SwapPreservation.passExprArg_eq (fingerprint := "17380746619951874757")
The value a call that returns a reference gives, whether an operand returns a reference, the rejection of a place through an element of an `Int`, the name of the body a call instantiates, the record of that instantiation, the passing of a place or of any other operand to a parameter, and the typing of a call's receiver and arguments before its misfit, are the same under the declarations of the explicit form, for every check of the operands themselves. The explicit form keeps every function, struct and method with its name, parameters and result, and whether a struct declares an `__init__`.
:::

:::readable MojoGrimoire.Check.SwapPreservation.cleanup_eq MojoGrimoire.Check.SwapPreservation.gettersHaveCleanup_eq MojoGrimoire.Check.SwapPreservation.endDrops_eq MojoGrimoire.Check.SwapPreservation.getterOperand_eq MojoGrimoire.Check.SwapPreservation.readCaptured_eq MojoGrimoire.Check.SwapPreservation.readBorrowingArgs_eq MojoGrimoire.Check.SwapPreservation.checkPreCall_eq MojoGrimoire.Check.SwapPreservation.checkPrintLiteralDrops_eq MojoGrimoire.Check.SwapPreservation.checkCleanup_eq (fingerprint := "13228372803451460495")
Whether a call through a getter is followed by destructions, the destruction of the places released after an operation, the operand a getter reads, the reads of the operands a getter captures and of the arguments that borrow from a destroyed place, and the destructions before and after an operation, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.rank_eq MojoGrimoire.Check.SwapPreservation.callLoadOrder_eq MojoGrimoire.Check.SwapPreservation.loads_eq MojoGrimoire.Check.SwapPreservation.checkGetterLoads_eq MojoGrimoire.Check.SwapPreservation.finishGetterLoads_eq MojoGrimoire.Check.SwapPreservation.checkArgLiteralDrops_eq MojoGrimoire.Check.SwapPreservation.forM_checkArgLiteralDrops_eq MojoGrimoire.Check.SwapPreservation.finishCall_eq (fingerprint := "7250012516472420560")
The order in which the loads of a call's getter arguments are checked, each load, and the checks that finish a call once its arguments are read, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.hasMethod_eq MojoGrimoire.Check.SwapPreservation.form_eq MojoGrimoire.Check.SwapPreservation.formTy_eq MojoGrimoire.Check.SwapPreservation.operandTy_eq MojoGrimoire.Check.SwapPreservation.lacks_eq MojoGrimoire.Check.SwapPreservation.missingGetter_eq MojoGrimoire.Check.SwapPreservation.rejectMissingGetter_eq MojoGrimoire.Check.SwapPreservation.unaryMisfit_eq MojoGrimoire.Check.SwapPreservation.testResultTy_eq MojoGrimoire.Check.SwapPreservation.throughGetter_eq MojoGrimoire.Check.SwapPreservation.structMethod_eq MojoGrimoire.Check.SwapPreservation.structMisfit_eq (fingerprint := "14093146071288364543")
Whether a type has a method, the type an operand's form gives, the method a type lacks, the missing getter of a subscript of a struct with a setter and no getter and the check that rejects it, the misfit of a unary operator, whether an expression is a test of a struct's `__bool__`, whether a type has an `__invert__`, its type, and the result of a unary operator, whether a place goes through a struct's getter, and the misfit of a struct's method, are the same, and a struct's method of a given name is the method of the source with its body made explicit, so it has the same parameters and result under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.invertible_eq MojoGrimoire.Check.SwapPreservation.invertTy_eq MojoGrimoire.Check.SwapPreservation.methodCall_eq MojoGrimoire.Check.SwapPreservation.unaryOperandMisfit_eq MojoGrimoire.Check.SwapPreservation.methodUnaryTy_eq MojoGrimoire.Check.SwapPreservation.lenCall_eq MojoGrimoire.Check.SwapPreservation.rejectNoneCopy_eq MojoGrimoire.Check.SwapPreservation.rejectCalledVar_eq MojoGrimoire.Check.SwapPreservation.calledMethodSig_eq MojoGrimoire.Check.SwapPreservation.seqCallMisfit_eq (fingerprint := "6951689195739229876")
A method call, the misfit of a unary operator, the type of a unary operator, a call of `len`, the rejection of a copy of a value that cannot be copied, of a call of a variable, the signature of a called method, and the misfit of a call of a comparison method from the types of its receiver and its named operand, are the same under the declarations of the explicit form, for every check of the arguments.
:::
