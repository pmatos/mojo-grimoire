import VersoManual
import MojoGrimoire.Check.ElaborationSwapCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls under the declarations of the explicit form" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.SwapPreservation.refResult_eq MojoGrimoire.Check.SwapPreservation.returnsRef_eq MojoGrimoire.Check.SwapPreservation.copiesRef_eq MojoGrimoire.Check.SwapPreservation.valueArg_eq MojoGrimoire.Check.SwapPreservation.rejectIntElem_eq MojoGrimoire.Check.SwapPreservation.calleeBody_eq MojoGrimoire.Check.SwapPreservation.instCall_eq MojoGrimoire.Check.SwapPreservation.passIntElem_eq MojoGrimoire.Check.SwapPreservation.recheckIntElemArgs_eq MojoGrimoire.Check.SwapPreservation.expectCopyArg_eq MojoGrimoire.Check.SwapPreservation.passPlace_eq MojoGrimoire.Check.SwapPreservation.passPlaceArg_eq MojoGrimoire.Check.SwapPreservation.typeFirst_eq MojoGrimoire.Check.SwapPreservation.passExprArg_eq MojoGrimoire.Check.SwapPreservation.passTransferArg_eq MojoGrimoire.Check.SwapPreservation.funTy_elabFun MojoGrimoire.Check.SwapPreservation.funRefTy_eq MojoGrimoire.Check.SwapPreservation.valueAt_eq MojoGrimoire.Check.SwapPreservation.funRefAt_eq MojoGrimoire.Check.SwapPreservation.checkValueCall_eq
The value a call that returns a reference gives, whether an operand returns a reference, whether a call is known to return a reference before it is checked, the checks of a copied place and a value argument, the temporary a place through an element of an `Int` is passed as and the rejection of one that a change invalidated, the name of the body a call instantiates, the record of that instantiation, the passing of a place, through the element of an `Int` included, or of a transfer or any other operand to a parameter, the typing of a call's receiver and arguments before its misfit, the type
of a function used as a value, its conversion to an expected type and the check of a call of a value, are the same under the declarations of the explicit form, for every check of the operands themselves. The explicit form keeps every function, struct and method with its name, parameters and result, and whether a struct declares an `__init__`.
:::

:::readable MojoGrimoire.Check.SwapPreservation.cleanup_eq MojoGrimoire.Check.SwapPreservation.gettersHaveCleanup_eq MojoGrimoire.Check.SwapPreservation.endDrops_eq MojoGrimoire.Check.SwapPreservation.getterOperand_eq MojoGrimoire.Check.SwapPreservation.readCaptured_eq MojoGrimoire.Check.SwapPreservation.readBorrowingArgs_eq MojoGrimoire.Check.SwapPreservation.checkPreCall_eq MojoGrimoire.Check.SwapPreservation.checkPrintLiteralDrops_eq MojoGrimoire.Check.SwapPreservation.checkCleanup_eq
Whether a call through a getter is followed by destructions, the destruction of the places released after an operation, the operand a getter reads, the reads of the operands a getter captures and of the arguments that borrow from a destroyed place, and the destructions before and after an operation, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.rank_eq MojoGrimoire.Check.SwapPreservation.callLoadOrder_eq MojoGrimoire.Check.SwapPreservation.loads_eq MojoGrimoire.Check.SwapPreservation.checkGetterLoads_eq MojoGrimoire.Check.SwapPreservation.finishGetterLoads_eq MojoGrimoire.Check.SwapPreservation.checkArgLiteralDrops_eq MojoGrimoire.Check.SwapPreservation.forM_checkArgLiteralDrops_eq MojoGrimoire.Check.SwapPreservation.finishCall_eq
The order in which the loads of a call's getter arguments are checked, each load, and the checks that finish a call once its arguments are read, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.hasMethod_eq MojoGrimoire.Check.SwapPreservation.form_eq MojoGrimoire.Check.SwapPreservation.formTy_eq MojoGrimoire.Check.SwapPreservation.operandTy_eq MojoGrimoire.Check.SwapPreservation.lacks_eq MojoGrimoire.Check.SwapPreservation.missingGetter_eq MojoGrimoire.Check.SwapPreservation.rejectMissingGetter_eq MojoGrimoire.Check.SwapPreservation.unaryMisfit_eq MojoGrimoire.Check.SwapPreservation.testResultTy_eq MojoGrimoire.Check.SwapPreservation.throughGetter_eq MojoGrimoire.Check.SwapPreservation.structMethod_eq
Whether a type has a method, the type an operand's form gives, the method a type lacks, the missing getter of a subscript of a struct with a setter and no getter and the check that rejects it, the misfit of a unary operator, whether an expression is a test of a struct's `__bool__`, whether a type has an `__invert__`, its type, and the result of a unary operator, and whether a place goes through a struct's getter are the same, and a struct's method of a given name is the method of the source with its body made explicit, so it has the same parameters and result under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.invertible_eq MojoGrimoire.Check.SwapPreservation.invertTy_eq MojoGrimoire.Check.SwapPreservation.fillLoc_eq MojoGrimoire.Check.SwapPreservation.genericLocs_eq MojoGrimoire.Check.SwapPreservation.methodLocs_eq MojoGrimoire.Check.SwapPreservation.methodArgLocs_eq MojoGrimoire.Check.SwapPreservation.methodCall_eq MojoGrimoire.Check.SwapPreservation.unaryOperandMisfit_eq MojoGrimoire.Check.SwapPreservation.methodUnaryTy_eq MojoGrimoire.Check.SwapPreservation.lenCall_eq MojoGrimoire.Check.SwapPreservation.rejectNoneCopy_eq MojoGrimoire.Check.SwapPreservation.rejectCalledVar_eq MojoGrimoire.Check.SwapPreservation.calledMethodSig_eq MojoGrimoire.Check.SwapPreservation.seqCallMisfit_eq
The locations that a method call's arguments pass, a generic parameter's and a generic index included, a method call, the misfit of a unary operator, the type of a unary operator, a call of `len`, the rejection of a copy of a value that cannot be copied, of a call of a variable, the signature of a called method, and the misfit of a call of a comparison method from the types of its receiver and its named operand, are the same under the declarations of the explicit form, for every check of the arguments.
:::

:::readable MojoGrimoire.Check.SwapPreservation.deadCall_eq
Making releases explicit preserves whether a call identifies a
consumed argument and what error reading its result gives.
:::

```pins
MojoGrimoire.Check.SwapPreservation.deadCall_eq 141063188864442483

MojoGrimoire.Check.SwapPreservation.fillLoc_eq 3209174033850008179

MojoGrimoire.Check.SwapPreservation.methodLocs_eq 14495389586400292319

MojoGrimoire.Check.SwapPreservation.genericLocs_eq 15739296433911392189

MojoGrimoire.Check.SwapPreservation.refResult_eq 1707132700543141316

MojoGrimoire.Check.SwapPreservation.returnsRef_eq 13105335876592664571

MojoGrimoire.Check.SwapPreservation.rejectIntElem_eq 12927665477167742303

MojoGrimoire.Check.SwapPreservation.calleeBody_eq 1219662623454974288

MojoGrimoire.Check.SwapPreservation.instCall_eq 2937662531548432995

MojoGrimoire.Check.SwapPreservation.passIntElem_eq 11879924166250652843

MojoGrimoire.Check.SwapPreservation.recheckIntElemArgs_eq 8452714580750575402

MojoGrimoire.Check.SwapPreservation.passPlace_eq 5051260638787794214

MojoGrimoire.Check.SwapPreservation.passPlaceArg_eq 14022552234781025801

MojoGrimoire.Check.SwapPreservation.typeFirst_eq 13526784504460420131

MojoGrimoire.Check.SwapPreservation.passExprArg_eq 8885753841703365607

MojoGrimoire.Check.SwapPreservation.cleanup_eq 3447624984048506113

MojoGrimoire.Check.SwapPreservation.gettersHaveCleanup_eq 18104158486733489519

MojoGrimoire.Check.SwapPreservation.endDrops_eq 18226190702254402397

MojoGrimoire.Check.SwapPreservation.getterOperand_eq 1946282281001313577

MojoGrimoire.Check.SwapPreservation.readCaptured_eq 2301167732561188819

MojoGrimoire.Check.SwapPreservation.readBorrowingArgs_eq 143831588983453993

MojoGrimoire.Check.SwapPreservation.checkPreCall_eq 5934628029338913365

MojoGrimoire.Check.SwapPreservation.checkPrintLiteralDrops_eq 2954851718572691189

MojoGrimoire.Check.SwapPreservation.checkCleanup_eq 17533793654960185543

MojoGrimoire.Check.SwapPreservation.rank_eq 13131017942056636284

MojoGrimoire.Check.SwapPreservation.callLoadOrder_eq 2272150354367393174

MojoGrimoire.Check.SwapPreservation.loads_eq 10549049148550872819

MojoGrimoire.Check.SwapPreservation.checkGetterLoads_eq 6424598482950865887

MojoGrimoire.Check.SwapPreservation.finishGetterLoads_eq 558049036692366875

MojoGrimoire.Check.SwapPreservation.checkArgLiteralDrops_eq 10938017166801189084

MojoGrimoire.Check.SwapPreservation.forM_checkArgLiteralDrops_eq 1883806554077248887

MojoGrimoire.Check.SwapPreservation.finishCall_eq 15628381323973163277

MojoGrimoire.Check.SwapPreservation.hasMethod_eq 9501915213200964350

MojoGrimoire.Check.SwapPreservation.form_eq 4210749382275456593

MojoGrimoire.Check.SwapPreservation.formTy_eq 14462826904143552172

MojoGrimoire.Check.SwapPreservation.operandTy_eq 15058068959102752943

MojoGrimoire.Check.SwapPreservation.lacks_eq 11691075176134120861

MojoGrimoire.Check.SwapPreservation.missingGetter_eq 9659312072472395893

MojoGrimoire.Check.SwapPreservation.rejectMissingGetter_eq 9404874598920168410

MojoGrimoire.Check.SwapPreservation.unaryMisfit_eq 15580021005572063569

MojoGrimoire.Check.SwapPreservation.throughGetter_eq 10296116476122641950

MojoGrimoire.Check.SwapPreservation.structMethod_eq 17910283647322698733

MojoGrimoire.Check.SwapPreservation.methodCall_eq 1976174840319506219

MojoGrimoire.Check.SwapPreservation.methodArgLocs_eq 14469626813426519540

MojoGrimoire.Check.SwapPreservation.methodUnaryTy_eq 13550931352037710935

MojoGrimoire.Check.SwapPreservation.lenCall_eq 113887012436126096

MojoGrimoire.Check.SwapPreservation.rejectNoneCopy_eq 2384508368775698260

MojoGrimoire.Check.SwapPreservation.rejectCalledVar_eq 6619233768291619973

MojoGrimoire.Check.SwapPreservation.calledMethodSig_eq 4809985985949048791

MojoGrimoire.Check.SwapPreservation.seqCallMisfit_eq 13580185493883406720

MojoGrimoire.Check.SwapPreservation.passTransferArg_eq 15518564842461536925

MojoGrimoire.Check.SwapPreservation.copiesRef_eq 10176338804299305978

MojoGrimoire.Check.SwapPreservation.valueArg_eq 6292871820114179016

MojoGrimoire.Check.SwapPreservation.testResultTy_eq 9142717056563594447

MojoGrimoire.Check.SwapPreservation.invertible_eq 4294846100769252154

MojoGrimoire.Check.SwapPreservation.invertTy_eq 10599939120913238398

MojoGrimoire.Check.SwapPreservation.unaryOperandMisfit_eq 7897393976067482797

MojoGrimoire.Check.SwapPreservation.funTy_elabFun 790430078936405290

MojoGrimoire.Check.SwapPreservation.funRefTy_eq 6945900188238969840

MojoGrimoire.Check.SwapPreservation.checkValueCall_eq 3539130248536561798

MojoGrimoire.Check.SwapPreservation.valueAt_eq 997928789539347646

MojoGrimoire.Check.SwapPreservation.funRefAt_eq 17311557067654581853

MojoGrimoire.Check.SwapPreservation.expectCopyArg_eq 13765077001735945267
```
