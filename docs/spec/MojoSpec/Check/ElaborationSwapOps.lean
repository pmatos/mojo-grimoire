import VersoManual
import MojoGrimoire.Check.ElaborationSwapOps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operators, literals and `range` under the declarations of the explicit form" =>

:::moduleDocs (fingerprint := "12991113356264534094")
:::

:::readable MojoGrimoire.Check.SwapPreservation.operandTy_fun MojoGrimoire.Check.SwapPreservation.passLeft_eq MojoGrimoire.Check.SwapPreservation.testOperand_eq MojoGrimoire.Check.SwapPreservation.leftConvention_eq MojoGrimoire.Check.SwapPreservation.sameTest_eq MojoGrimoire.Check.SwapPreservation.lackingTy_eq MojoGrimoire.Check.SwapPreservation.leftLacks_eq MojoGrimoire.Check.SwapPreservation.leftTest_eq MojoGrimoire.Check.SwapPreservation.copiedLate_eq MojoGrimoire.Check.SwapPreservation.copiedValue_eq (fingerprint := "874473318530873715")
The type of an operand's form, the `__bool__` method of a struct, which the explicit form gives the same parameters and result, and so the passing of a short-circuit's left operand to it, its test, its convention, the type whose method a left operand lacks, and the copies it makes, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.binaryMisfit_eq MojoGrimoire.Check.SwapPreservation.methodBinaryTy_eq MojoGrimoire.Check.SwapPreservation.checkedBinaryTy_eq MojoGrimoire.Check.SwapPreservation.operandFit_eq MojoGrimoire.Check.SwapPreservation.heldCopy_eq MojoGrimoire.Check.SwapPreservation.keepsBefore_eq MojoGrimoire.Check.SwapPreservation.typedSimdLeft_eq MojoGrimoire.Check.SwapPreservation.before_operandMisfit_eq MojoGrimoire.Check.SwapPreservation.operandMisfit_eq MojoGrimoire.Check.SwapPreservation.byRef_eq MojoGrimoire.Check.SwapPreservation.rightParamOf_eq (fingerprint := "5257373996507614417")
The misfit and the type of a binary operator, how a literal operand fits the other operand, whether a literal holds a place that is not copied implicitly, which rule of comparison applies, and whether an operand is passed by reference, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.checkLogicTemps_eq MojoGrimoire.Check.SwapPreservation.checkBinaryTemps_eq MojoGrimoire.Check.SwapPreservation.convertedConstraint_eq MojoGrimoire.Check.SwapPreservation.conversionConstraint_eq MojoGrimoire.Check.SwapPreservation.heldLeft_eq MojoGrimoire.Check.SwapPreservation.readsSelf_eq MojoGrimoire.Check.SwapPreservation.boolRhsMisfit_eq MojoGrimoire.Check.SwapPreservation.checkBinary_eq (fingerprint := "16207205710264407485")
The destructions around a binary operation and around a short-circuit's right operand, the constraint that a converted right literal violates and the report of it before its elements are built, whether a comparison's left literal holds a place that is not copied implicitly and how it then fits, whether an addition or a multiplication reads a list operand in place, the misfit of a `Bool` compared with a literal whose first element is of another type, and the check of a binary operation itself, are the same under the declarations of the explicit form, for every check of its operands.
:::

:::readable MojoGrimoire.Check.SwapPreservation.checkIterableElems_eq MojoGrimoire.Check.SwapPreservation.intMisfit_eq MojoGrimoire.Check.SwapPreservation.readIntElems_eq MojoGrimoire.Check.SwapPreservation.rejectIntElems_eq MojoGrimoire.Check.SwapPreservation.readRangeArgs_eq (fingerprint := "1645115730999575294")
The elements of a literal passed as an iterable, the misfit and the reads of the elements of a nested literal of `Int`s, and the reads of the arguments of `range`, are the same under the declarations of the explicit form, for every check of the elements, by induction on the elements.
:::
