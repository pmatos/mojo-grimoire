import VersoManual
import MojoGrimoire.Check.ElaborationSwapOps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operators, literals and `range` under the declarations of the explicit form" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.SwapPreservation.operandTy_fun MojoGrimoire.Check.SwapPreservation.passLeft_eq MojoGrimoire.Check.SwapPreservation.testOperand_eq MojoGrimoire.Check.SwapPreservation.leftConvention_eq MojoGrimoire.Check.SwapPreservation.sameTest_eq MojoGrimoire.Check.SwapPreservation.lackingTy_eq MojoGrimoire.Check.SwapPreservation.leftLacks_eq MojoGrimoire.Check.SwapPreservation.leftTest_eq MojoGrimoire.Check.SwapPreservation.copiedLate_eq MojoGrimoire.Check.SwapPreservation.copiedValue_eq
The type of an operand's form, the `__bool__` method of a struct, which the explicit form gives the same parameters and result, and so the passing of a short-circuit's left operand to it, its test, its convention, the type whose method a left operand lacks, and the copies it makes, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.binaryMisfit_eq MojoGrimoire.Check.SwapPreservation.methodBinaryTy_eq MojoGrimoire.Check.SwapPreservation.checkedBinaryTy_eq MojoGrimoire.Check.SwapPreservation.operandFit_eq MojoGrimoire.Check.SwapPreservation.heldCopy_eq MojoGrimoire.Check.SwapPreservation.keepsBefore_eq MojoGrimoire.Check.SwapPreservation.before_operandMisfit_eq MojoGrimoire.Check.SwapPreservation.operandMisfit_eq MojoGrimoire.Check.SwapPreservation.byRef_eq MojoGrimoire.Check.SwapPreservation.rightParamOf_eq
The misfit and the type of a binary operator, how a literal operand fits the other operand, whether a literal holds a place that is not copied implicitly, which rule of comparison applies, and whether an operand is passed by reference, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.checkLogicTemps_eq MojoGrimoire.Check.SwapPreservation.checkBinaryTemps_eq MojoGrimoire.Check.SwapPreservation.convertedConstraint_eq MojoGrimoire.Check.SwapPreservation.conversionConstraint_eq MojoGrimoire.Check.SwapPreservation.heldLeft_eq MojoGrimoire.Check.SwapPreservation.readsSelf_eq MojoGrimoire.Check.SwapPreservation.boolRhsMisfit_eq MojoGrimoire.Check.SwapPreservation.checkBinary_eq
The destructions around a binary operation and around a short-circuit's right operand, the constraint that a converted right literal violates and the report of it before its elements are built, whether a comparison's left literal holds a place that is not copied implicitly and how it then fits, whether an addition or a multiplication reads a list operand in place, the misfit of a `Bool` compared with a literal whose first element is of another type, and the check of a binary operation itself, are the same under the declarations of the explicit form, for every check of its operands.
:::

:::readable MojoGrimoire.Check.SwapPreservation.checkIterableElems_eq MojoGrimoire.Check.SwapPreservation.readInitReceiver_eq MojoGrimoire.Check.SwapPreservation.checkListSource_eq MojoGrimoire.Check.SwapPreservation.intMisfit_eq MojoGrimoire.Check.SwapPreservation.readIntElems_eq MojoGrimoire.Check.SwapPreservation.rejectIntElems_eq MojoGrimoire.Check.SwapPreservation.readRangeArgs_eq
The elements of a literal passed as an iterable, the misfit and the reads of the elements of a nested literal of `Int`s, and the reads of the arguments of `range`, are the same under the declarations of the explicit form, for every check of the elements, by induction on the elements.
:::

```pins
MojoGrimoire.Check.SwapPreservation.operandTy_fun 6722546051308967879

MojoGrimoire.Check.SwapPreservation.passLeft_eq 5309304462596319668

MojoGrimoire.Check.SwapPreservation.testOperand_eq 7891164446986498591

MojoGrimoire.Check.SwapPreservation.leftConvention_eq 12984074752318345530

MojoGrimoire.Check.SwapPreservation.sameTest_eq 8868287885492201006

MojoGrimoire.Check.SwapPreservation.lackingTy_eq 18257701998907854623

MojoGrimoire.Check.SwapPreservation.leftLacks_eq 18169228305724397758

MojoGrimoire.Check.SwapPreservation.leftTest_eq 15078258977641725065

MojoGrimoire.Check.SwapPreservation.copiedLate_eq 17317138848799161222

MojoGrimoire.Check.SwapPreservation.copiedValue_eq 4143568277526695094

MojoGrimoire.Check.SwapPreservation.binaryMisfit_eq 5199932172527472263

MojoGrimoire.Check.SwapPreservation.methodBinaryTy_eq 4826253077967310971

MojoGrimoire.Check.SwapPreservation.checkedBinaryTy_eq 12875053049446866493

MojoGrimoire.Check.SwapPreservation.operandFit_eq 3191653757752466942

MojoGrimoire.Check.SwapPreservation.heldCopy_eq 889163118669497982

MojoGrimoire.Check.SwapPreservation.keepsBefore_eq 2621579443299281144

MojoGrimoire.Check.SwapPreservation.before_operandMisfit_eq 13963033620789268485

MojoGrimoire.Check.SwapPreservation.operandMisfit_eq 2723820330621309881

MojoGrimoire.Check.SwapPreservation.byRef_eq 974942463968090985

MojoGrimoire.Check.SwapPreservation.rightParamOf_eq 8053768043942699096

MojoGrimoire.Check.SwapPreservation.checkLogicTemps_eq 15785484268085893744

MojoGrimoire.Check.SwapPreservation.checkBinaryTemps_eq 3159239879925185598

MojoGrimoire.Check.SwapPreservation.heldLeft_eq 5230179028508032465

MojoGrimoire.Check.SwapPreservation.readsSelf_eq 8656887987304917469

MojoGrimoire.Check.SwapPreservation.boolRhsMisfit_eq 6490171746335603027

MojoGrimoire.Check.SwapPreservation.checkBinary_eq 17825118163415488071

MojoGrimoire.Check.SwapPreservation.checkIterableElems_eq 501740113967517946

MojoGrimoire.Check.SwapPreservation.intMisfit_eq 3308025890681033124

MojoGrimoire.Check.SwapPreservation.readIntElems_eq 2968846422668531328

MojoGrimoire.Check.SwapPreservation.rejectIntElems_eq 3087536183706531604

MojoGrimoire.Check.SwapPreservation.readRangeArgs_eq 8114828060115212746

MojoGrimoire.Check.SwapPreservation.convertedConstraint_eq 4061586625850243289

MojoGrimoire.Check.SwapPreservation.conversionConstraint_eq 149607156242601521

MojoGrimoire.Check.SwapPreservation.readInitReceiver_eq 15795168559020489004

MojoGrimoire.Check.SwapPreservation.checkListSource_eq 11045187923142566435
```
