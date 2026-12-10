import VersoManual
import MojoGrimoire.Check.ElaborationSwapBase
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Locating operands under the declarations of the explicit form" =>

:::moduleDocs (fingerprint := "15637188113286478142")
:::

:::readable MojoGrimoire.Check.SwapPreservation.byValueIn_eq MojoGrimoire.Check.SwapPreservation.passedByValue_eq (fingerprint := "10297695075379224691")
Whether a value of a type is used by value, and so whether a parameter takes its argument by value, is the same under the declarations of the explicit form, which keep every struct with whether it is register-passable.
:::

:::readable MojoGrimoire.Check.SwapPreservation.builtinName_eq MojoGrimoire.Check.SwapPreservation.builtinRange_eq MojoGrimoire.Check.SwapPreservation.intIndexed_eq MojoGrimoire.Check.SwapPreservation.intElem_eq MojoGrimoire.Check.SwapPreservation.intElemBool_eq MojoGrimoire.Check.SwapPreservation.requireImplicitCopy_eq MojoGrimoire.Check.SwapPreservation.requireCopyable_eq MojoGrimoire.Check.SwapPreservation.usePlace_eq MojoGrimoire.Check.SwapPreservation.requireTransferable_eq (fingerprint := "2806852056193983747")
Whether a name is one of the standard library's, and so whether a call is one of `range`, is the same under the declarations of the explicit form, which keep every struct and function name. So are whether a place is an element of an `Int`, the implicit and the explicit copy of a value of a type, the use of a place as a value or a reference, and the check that a place could be transferred.
:::

:::readable MojoGrimoire.Check.SwapPreservation.lateCall_eq MojoGrimoire.Check.SwapPreservation.lateArgs_eq MojoGrimoire.Check.SwapPreservation.locOfAs_eq MojoGrimoire.Check.SwapPreservation.originsOf_eq MojoGrimoire.Check.SwapPreservation.locOf_eq MojoGrimoire.Check.SwapPreservation.tempOrigin_eq MojoGrimoire.Check.SwapPreservation.tempArgs_eq MojoGrimoire.Check.SwapPreservation.possibleLocation_eq MojoGrimoire.Check.SwapPreservation.placeShape_eq MojoGrimoire.Check.SwapPreservation.passedPlace_eq (fingerprint := "6416142980744574324")
Whether an operand is read late, its origins, whether it may be changed through, by any test of mutability, and whether it holds a temporary origin argument at any depth, are the same under the declarations of the explicit form, for every operand, with releases around it or not, and for every treatment of temporary origin arguments. So are the shape of a place, and the location that a place or an operand passes to a call.
:::

:::readable MojoGrimoire.Check.SwapPreservation.locationArgs_eq MojoGrimoire.Check.SwapPreservation.changePlace_eq MojoGrimoire.Check.SwapPreservation.changedArgs_eq MojoGrimoire.Check.SwapPreservation.locsOf_eq MojoGrimoire.Check.SwapPreservation.recheckLocs_eq MojoGrimoire.Check.SwapPreservation.lateLocs_eq MojoGrimoire.Check.SwapPreservation.lateLocsList_eq MojoGrimoire.Check.SwapPreservation.nestedLocs_eq MojoGrimoire.Check.SwapPreservation.elemLocs_eq MojoGrimoire.Check.SwapPreservation.elemLocsList_eq MojoGrimoire.Check.SwapPreservation.literalLocs_eq MojoGrimoire.Check.SwapPreservation.recheckPlaces_eq MojoGrimoire.Check.SwapPreservation.recheckLiterals_eq MojoGrimoire.Check.SwapPreservation.recheckArgs_eq MojoGrimoire.Check.SwapPreservation.firstElemLocs_eq (fingerprint := "13480825353254230")
The locations of a call's arguments, the places a call changes and the change it records, the places an operand reads late, also inside a literal or its first element, and the check that those places are unchanged once every operand is read, are the same under the declarations of the explicit form.
:::

:::readable MojoGrimoire.Check.SwapPreservation.notPlaceError_eq MojoGrimoire.Check.SwapPreservation.literalElem_eq MojoGrimoire.Check.SwapPreservation.iterableFits_eq MojoGrimoire.Check.SwapPreservation.iterableLiteralTy_eq MojoGrimoire.Check.SwapPreservation.holdsStrOrRange_eq MojoGrimoire.Check.SwapPreservation.holdsStrOrRangeList_eq MojoGrimoire.Check.SwapPreservation.rangeList_eq MojoGrimoire.Check.SwapPreservation.rejectIntLiteral_eq (fingerprint := "2057121156190894820")
The error for an operand that is no place, the element type of a literal, whether an iterable fits a list's element type, the type of a literal passed as an iterable, whether an operand holds a string or a call of `range`, the list built from a call of `range`, and the rejection of a nested literal of `Int`s, are the same under the declarations of the explicit form.
:::
