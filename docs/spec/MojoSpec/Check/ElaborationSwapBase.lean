import VersoManual
import MojoGrimoire.Check.ElaborationSwapBase
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Locating operands under the declarations of the explicit form" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.SwapPreservation.passedByValue_eq
Whether a parameter takes its argument by value is the same under the declarations of the explicit form, since a type is used by value there when it is in the source.
:::

:::readable MojoGrimoire.Check.SwapPreservation.builtinName_eq MojoGrimoire.Check.SwapPreservation.builtinRange_eq MojoGrimoire.Check.SwapPreservation.intIndexed_eq MojoGrimoire.Check.SwapPreservation.intElem_eq MojoGrimoire.Check.SwapPreservation.intElemBool_eq MojoGrimoire.Check.SwapPreservation.requireImplicitCopy_eq MojoGrimoire.Check.SwapPreservation.requireCopyable_eq MojoGrimoire.Check.SwapPreservation.usePlace_eq MojoGrimoire.Check.SwapPreservation.requireTransferable_eq
Whether a name is one of the standard library's, and so whether a call is one of `range`, is the same under the declarations of the explicit form, which keep every struct and function name. So are whether a place is an element of an `Int`, the implicit and the explicit copy of a value of a type, the use of a place as a value or a reference, and the check that a place could be transferred.
:::

:::readable MojoGrimoire.Check.SwapPreservation.lateCall_eq MojoGrimoire.Check.SwapPreservation.lateArgs_eq MojoGrimoire.Check.SwapPreservation.locOfAs_eq MojoGrimoire.Check.SwapPreservation.originsOf_eq MojoGrimoire.Check.SwapPreservation.locOf_eq MojoGrimoire.Check.SwapPreservation.tempOrigin_eq MojoGrimoire.Check.SwapPreservation.tempArgs_eq MojoGrimoire.Check.SwapPreservation.possibleLocation_eq MojoGrimoire.Check.SwapPreservation.placeShape_eq MojoGrimoire.Check.SwapPreservation.passedPlace_eq
Whether an operand is read late, its origins, whether it may be changed through, by any test of mutability, and whether it holds a temporary origin argument at any depth, are the same under the declarations of the explicit form, for every operand, with releases around it or not, and for every treatment of temporary origin arguments. So are the shape of a place, and the location that a place or an operand passes to a call.
:::

:::readable MojoGrimoire.Check.SwapPreservation.locationArgs_eq MojoGrimoire.Check.SwapPreservation.changePlace_eq MojoGrimoire.Check.SwapPreservation.changedArgs_eq MojoGrimoire.Check.SwapPreservation.locsOf_eq MojoGrimoire.Check.SwapPreservation.recheckLocs_eq MojoGrimoire.Check.SwapPreservation.lateLocs_eq MojoGrimoire.Check.SwapPreservation.lateLocsList_eq MojoGrimoire.Check.SwapPreservation.nestedLocs_eq MojoGrimoire.Check.SwapPreservation.elemLocs_eq MojoGrimoire.Check.SwapPreservation.elemLocsList_eq MojoGrimoire.Check.SwapPreservation.literalLocs_eq MojoGrimoire.Check.SwapPreservation.recheckPlaces_eq MojoGrimoire.Check.SwapPreservation.recheckLiterals_eq MojoGrimoire.Check.SwapPreservation.recheckArgs_eq MojoGrimoire.Check.SwapPreservation.firstElemLocs_eq
The locations of a call's arguments, the places a call changes and the change it records, the places an operand reads late, also inside a literal or its first element, and the check that those places are unchanged once every operand is read, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.notPlaceError_eq MojoGrimoire.Check.SwapPreservation.literalElem_eq MojoGrimoire.Check.SwapPreservation.iterableFits_eq MojoGrimoire.Check.SwapPreservation.iterableLiteralTy_eq MojoGrimoire.Check.SwapPreservation.holdsStrOrRange_eq MojoGrimoire.Check.SwapPreservation.holdsStrOrRangeList_eq MojoGrimoire.Check.SwapPreservation.rangeList_eq MojoGrimoire.Check.SwapPreservation.rejectIntLiteral_eq
The error for an operand that is no place, the element type of a literal, whether an iterable fits a list's element type, the type and late reads of a literal passed as an iterable, whether an operand holds a string or a call of `range`, the list built from a call of `range`, and the rejection of a nested literal of `Int`s, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.originNames_eq MojoGrimoire.Check.SwapPreservation.methodSignature_eq MojoGrimoire.Check.SwapPreservation.resolvedFrom_eq MojoGrimoire.Check.SwapPreservation.resolvedInOrder_eq MojoGrimoire.Check.SwapPreservation.methodResolution_eq MojoGrimoire.Check.SwapPreservation.funResolution_eq MojoGrimoire.Check.SwapPreservation.calleeResolution_eq MojoGrimoire.Check.SwapPreservation.structMisfit_eq MojoGrimoire.Check.SwapPreservation.resolveCallee_eq MojoGrimoire.Check.SwapPreservation.lateResolution_eq
Making releases explicit preserves every signature and every struct.
It preserves the names of a declared origin, the resolution of structs
in declaration order, and the resolution of a free function or a method
at first use. This includes a repeated operator with a wrong operand
count or invalid in-place result. A method lookup reports the same
misfit, and a call reports the same error whether it resolves its callee
before or after typing its arguments.
:::

:::readable MojoGrimoire.Check.SwapPreservation.registerOrigins_eq
Making releases explicit preserves the restriction on register-passable
origins after all names resolve.
:::

```pins
MojoGrimoire.Check.SwapPreservation.registerOrigins_eq 822537985038946453

MojoGrimoire.Check.SwapPreservation.passedByValue_eq 16776198286265130808

MojoGrimoire.Check.SwapPreservation.builtinName_eq 11162873137636038352

MojoGrimoire.Check.SwapPreservation.builtinRange_eq 8107989560177921412

MojoGrimoire.Check.SwapPreservation.intIndexed_eq 10084861481182546236

MojoGrimoire.Check.SwapPreservation.intElem_eq 1222362658012816769

MojoGrimoire.Check.SwapPreservation.intElemBool_eq 9609891889690565573

MojoGrimoire.Check.SwapPreservation.requireImplicitCopy_eq 10494868687602826042

MojoGrimoire.Check.SwapPreservation.usePlace_eq 8261051356729854471

MojoGrimoire.Check.SwapPreservation.requireTransferable_eq 1036656864792474688

MojoGrimoire.Check.SwapPreservation.lateCall_eq 12325932020613311494

MojoGrimoire.Check.SwapPreservation.lateArgs_eq 10677540445139018258

MojoGrimoire.Check.SwapPreservation.locOfAs_eq 2419870106578082537

MojoGrimoire.Check.SwapPreservation.originsOf_eq 18247952594590411124

MojoGrimoire.Check.SwapPreservation.locOf_eq 13656590803709036812

MojoGrimoire.Check.SwapPreservation.tempOrigin_eq 11990862746997038914

MojoGrimoire.Check.SwapPreservation.tempArgs_eq 9881768218868646134

MojoGrimoire.Check.SwapPreservation.possibleLocation_eq 319105481171805997

MojoGrimoire.Check.SwapPreservation.placeShape_eq 13241192422463935020

MojoGrimoire.Check.SwapPreservation.passedPlace_eq 14428447956738073459

MojoGrimoire.Check.SwapPreservation.locationArgs_eq 13396314138278798358

MojoGrimoire.Check.SwapPreservation.changePlace_eq 7608000357365688041

MojoGrimoire.Check.SwapPreservation.changedArgs_eq 11539746544843635691

MojoGrimoire.Check.SwapPreservation.locsOf_eq 5148625896583005781

MojoGrimoire.Check.SwapPreservation.recheckLocs_eq 10701115768282741870

MojoGrimoire.Check.SwapPreservation.lateLocs_eq 1605572161537143633

MojoGrimoire.Check.SwapPreservation.lateLocsList_eq 14726514447861229708

MojoGrimoire.Check.SwapPreservation.nestedLocs_eq 15925554541865418018

MojoGrimoire.Check.SwapPreservation.literalLocs_eq 15590902353023293211

MojoGrimoire.Check.SwapPreservation.recheckPlaces_eq 16901881062621130422

MojoGrimoire.Check.SwapPreservation.recheckLiterals_eq 6907898442055994480

MojoGrimoire.Check.SwapPreservation.recheckArgs_eq 4788230469939173257

MojoGrimoire.Check.SwapPreservation.firstElemLocs_eq 3654624096887563008

MojoGrimoire.Check.SwapPreservation.notPlaceError_eq 12928455833836027347

MojoGrimoire.Check.SwapPreservation.literalElem_eq 2243716145484739708

MojoGrimoire.Check.SwapPreservation.iterableFits_eq 10640128034161703211

MojoGrimoire.Check.SwapPreservation.iterableLiteralTy_eq 20760250054942634

MojoGrimoire.Check.SwapPreservation.holdsStrOrRange_eq 732028635413625830

MojoGrimoire.Check.SwapPreservation.holdsStrOrRangeList_eq 17495715958243252546

MojoGrimoire.Check.SwapPreservation.rangeList_eq 1470837399060079603

MojoGrimoire.Check.SwapPreservation.rejectIntLiteral_eq 14551000304889605104

MojoGrimoire.Check.SwapPreservation.elemLocs_eq 4070761249173941154

MojoGrimoire.Check.SwapPreservation.elemLocsList_eq 18034812603093801556

MojoGrimoire.Check.SwapPreservation.requireCopyable_eq 14228574019964288058

MojoGrimoire.Check.SwapPreservation.originNames_eq 16132805968960728798

MojoGrimoire.Check.SwapPreservation.methodSignature_eq 18163261004867487426

MojoGrimoire.Check.SwapPreservation.methodResolution_eq 16723967727450420887

MojoGrimoire.Check.SwapPreservation.funResolution_eq 17886741558408617824

MojoGrimoire.Check.SwapPreservation.calleeResolution_eq 2633219938098185572

MojoGrimoire.Check.SwapPreservation.structMisfit_eq 7440944645015276175

MojoGrimoire.Check.SwapPreservation.resolveCallee_eq 8509676190976207067

MojoGrimoire.Check.SwapPreservation.lateResolution_eq 12496723165204461566

MojoGrimoire.Check.SwapPreservation.resolvedFrom_eq 2638240080474737021

MojoGrimoire.Check.SwapPreservation.resolvedInOrder_eq 14344692832417113820
```
