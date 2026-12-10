import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Check.Elaboration
import MojoSpec.Check.ElaborationDecl
import MojoSpec.Check.ElaborationFold
import MojoSpec.Check.ElaborationStorage
import MojoSpec.Check.ElaborationSlots
import MojoSpec.Check.ElaborationLivenessInput
import MojoSpec.Check.ElaborationLiveness
import MojoSpec.Check.ElaborationFrame
import MojoSpec.Check.ElaborationEntry
import MojoSpec.Check.ElaborationDyingEntry
import MojoSpec.Check.ElaborationFunctionExit
import MojoSpec.Check.ElaborationEmptyBody
import MojoSpec.Check.ElaborationPassBody
import MojoSpec.Check.ElaborationBodies
import MojoSpec.Check.ElaborationTypes
import MojoSpec.Check.ElaborationFlow
import MojoSpec.Check.ElaborationFoldedBodies
import MojoSpec.Check.ElaborationValidation
import MojoSpec.Check.ElaborationFoldedPass
import MojoSpec.Check.ElaborationSignatureValidity
import MojoSpec.Check.ElaborationOriginTypes
import MojoSpec.Check.ElaborationTempAllocation
import MojoSpec.Check.ElaborationTempPrefix
import MojoSpec.Check.ElaborationReadableRoot
import MojoSpec.Check.ElaborationRootCleanup
import MojoSpec.Check.ElaborationOperationCleanup
import MojoSpec.Check.ElaborationCallBorrow
import MojoSpec.Check.ElaborationCallSlots
import MojoSpec.Check.ElaborationNamedCalls
import MojoSpec.Check.ElaborationCallState
import MojoSpec.Check.ElaborationCallArguments
import MojoSpec.Check.ElaborationCallOrder
import MojoSpec.Check.ElaborationCallChanges
import MojoSpec.Check.ElaborationCallReads
import MojoSpec.Check.ElaborationAcceptedCall
import MojoSpec.Check.ElaborationAcceptedMethod
import MojoSpec.Check.ElaborationTypeScope
import MojoSpec.Check.ElaborationTypeDrops
import MojoSpec.Check.ElaborationTypeRead
import MojoSpec.Check.ElaborationTypeFields
import MojoSpec.Check.ElaborationTypeOperations
import MojoSpec.Check.ElaborationTypeAlias
import MojoSpec.Check.RefFacts
import MojoSpec.Check.ElaborationTypeLocs
import MojoSpec.Check.ElaborationTypePreCall
import MojoSpec.Check.ElaborationTypeBinary
import MojoSpec.Check.ElaborationTypeElem
import MojoSpec.Check.ElaborationSwapBase
import MojoSpec.Check.ElaborationSwapCalls
import MojoSpec.Check.ElaborationSwapOps
import MojoSpec.Check.ElaborationSwapStep
import MojoSpec.Check.ElaborationSwapExpr
import MojoSpec.Check.ElaborationHidden
import MojoSpec.Check.ElaborationWraps
import MojoSpec.Check.ElaborationWrapsElab
import MojoSpec.Check.ElaborationWrapsSource
import MojoSpec.Check.ElaborationDropFrame
import MojoSpec.Check.ElaborationDropRead
import MojoSpec.Check.ElaborationDropIndex
import MojoSpec.Check.ElaborationDropFails
import MojoSpec.Check.ElaborationDropBelow
import MojoSpec.Check.ElaborationDropPlaces
import MojoSpec.Check.ElaborationDropLeaves
import MojoSpec.Check.ElaborationDropOperand
import MojoSpec.Check.ElaborationDropUnary
import MojoSpec.Check.ElaborationDropCopy
import MojoSpec.Check.ElaborationDropSubscript
import MojoSpec.Check.ElaborationDropIndexLists
import MojoSpec.Check.ElaborationDropIndexFit
import MojoSpec.Check.ElaborationDropIndexStep
import MojoSpec.Check.ElaborationDropArgWraps
import MojoSpec.Check.ElaborationDropArgs
import MojoSpec.Check.ElaborationDropPass
import MojoSpec.Check.ElaborationRootOperand
import MojoSpec.Check.ElaborationCopyBlock
import MojoSpec.Check.ElaborationTempEnd
import MojoSpec.Check.ElaborationManagedProgram
import MojoSpec.Check.ElaborationReceiverExit
import MojoSpec.Check.ElaborationInitReceiver
import MojoSpec.Check.ElaborationDeinitEntry
import MojoSpec.Check.ElaborationDeinitBody
import MojoSpec.Check.ElaborationReceiverAccepted
import MojoSpec.Check.ElaborationDeinitProgram
import MojoSpec.Check.ElaborationReceiverBodies

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable sections of the checks that compare a program with its
explicit form, and of the proofs that they agree. They continue the
chapter on validation, whose own file keeps the sections of the checks
themselves, so that each stays within the file-size budget.
-/

#doc (Manual) "The explicit form and its proofs" =>

The checks that compare a program with its explicit form, and the proofs
that they agree: the checks on the explicit form, the second pass and its
induction, and the sections that state what each check does.

{includeReadable "." MojoGrimoire.Check.Elaboration "Checking source and explicit code" MojoSpec.Check.Elaboration (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDecl "Declarations after elaboration" MojoSpec.Check.ElaborationDecl (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationFold "Constant conditions after elaboration" MojoSpec.Check.ElaborationFold (level := 1)}


{includeReadable "." MojoGrimoire.Check.ElaborationStorage "Storage checks after elaboration" MojoSpec.Check.ElaborationStorage (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationSlots "Checking the lifetime of a whole slot" MojoSpec.Check.ElaborationSlots (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationLivenessInput "Ownership targets of input expressions" MojoSpec.Check.ElaborationLivenessInput (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationLiveness "Keeping slots live across expressions" MojoSpec.Check.ElaborationLiveness (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationFrame "Checker state after a destruction" MojoSpec.Check.ElaborationFrame (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationEntry "Checking destruction on function entry" MojoSpec.Check.ElaborationEntry (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDyingEntry "Destroying owned parameters and dying fields on entry" MojoSpec.Check.ElaborationDyingEntry (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationFunctionExit "Parameters at the end of an empty body" MojoSpec.Check.ElaborationFunctionExit (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationEmptyBody "Validity of empty functions and methods" MojoSpec.Check.ElaborationEmptyBody (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationPassBody "Bodies consisting of pass statements" MojoSpec.Check.ElaborationPassBody (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationBodies "Corresponding declarations" MojoSpec.Check.ElaborationBodies (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypes "Type validity and missing returns" MojoSpec.Check.ElaborationTypes (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationFlow "Ownership validity in declaration order" MojoSpec.Check.ElaborationFlow (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationFoldedBodies "Validation of folded conditions" MojoSpec.Check.ElaborationFoldedBodies (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationValidation "From valid bodies to a valid explicit program" MojoSpec.Check.ElaborationValidation (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationFoldedPass "Folded conditions and strict indices on explicit bodies" MojoSpec.Check.ElaborationFoldedPass (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationSignatureValidity "Parameter types in accepted programs" MojoSpec.Check.ElaborationSignatureValidity (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationOriginTypes "Parameter types of reference-returning calls" MojoSpec.Check.ElaborationOriginTypes (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTempAllocation "Numbering temporary reference origins" MojoSpec.Check.ElaborationTempAllocation (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTempPrefix "Checking generated temporary declarations" MojoSpec.Check.ElaborationTempPrefix (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationReadableRoot "Readable owned variables" MojoSpec.Check.ElaborationReadableRoot (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationRootCleanup "Ending an ordered list of owned variables" MojoSpec.Check.ElaborationRootCleanup (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationOperationCleanup "Destruction around ordinary operations" MojoSpec.Check.ElaborationOperationCleanup (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationCallBorrow "Borrowed arguments at call entry" MojoSpec.Check.ElaborationCallBorrow (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationCallSlots "Whole slots used by a call" MojoSpec.Check.ElaborationCallSlots (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationNamedCalls "Free calls and methods on whole variables" MojoSpec.Check.ElaborationNamedCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationCallState "State observations during calls" MojoSpec.Check.ElaborationCallState (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationCallArguments "Initialization of named arguments" MojoSpec.Check.ElaborationCallArguments (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationCallOrder "Order and retries in argument validation" MojoSpec.Check.ElaborationCallOrder (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationCallChanges "Mutable calls and reference invalidation" MojoSpec.Check.ElaborationCallChanges (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationCallReads "Reading call operands at their saved positions" MojoSpec.Check.ElaborationCallReads (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationAcceptedCall "Last-use preservation for free calls" MojoSpec.Check.ElaborationAcceptedCall (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationAcceptedMethod "Last-use preservation for methods" MojoSpec.Check.ElaborationAcceptedMethod (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypeScope "Visible storage types" MojoSpec.Check.ElaborationTypeScope (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypeDrops "Destruction of typed storage" MojoSpec.Check.ElaborationTypeDrops (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypeRead "Reference and value reads" MojoSpec.Check.ElaborationTypeRead (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypeFields "Field reads after releases" MojoSpec.Check.ElaborationTypeFields (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypeOperations "Field copies and last-use releases" MojoSpec.Check.ElaborationTypeOperations (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypeAlias "In-place destruction through a reference" MojoSpec.Check.ElaborationTypeAlias (level := 1)}

{includeReadable "." MojoGrimoire.Check.RefFacts "Bindings to a place and reads through references" MojoSpec.Check.RefFacts (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypeLocs "Located operands in states of the same shape" MojoSpec.Check.ElaborationTypeLocs (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypePreCall "Destructions before a call" MojoSpec.Check.ElaborationTypePreCall (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypeBinary "Destructions around binary operations" MojoSpec.Check.ElaborationTypeBinary (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypeElem "Places through an element of an Int" MojoSpec.Check.ElaborationTypeElem (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationSwapBase "Locating operands under the explicit form" MojoSpec.Check.ElaborationSwapBase (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationSwapCalls "Calls under the explicit form" MojoSpec.Check.ElaborationSwapCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationSwapOps "Operators and literals under the explicit form" MojoSpec.Check.ElaborationSwapOps (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationSwapStep "The induction over the checks of expressions" MojoSpec.Check.ElaborationSwapStep (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationSwapExpr "Expressions under the explicit form" MojoSpec.Check.ElaborationSwapExpr (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationHidden "Hidden cells in the type pass" MojoSpec.Check.ElaborationHidden (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationWraps "Where releases are placed" MojoSpec.Check.ElaborationWraps (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationWrapsElab "Wrapping lemmas after elaboration" MojoSpec.Check.ElaborationWrapsElab (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationWrapsSource "Releases in the explicit form of a source expression" MojoSpec.Check.ElaborationWrapsSource (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropFrame "The frame of the second-pass induction" MojoSpec.Check.ElaborationDropFrame (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropRead "Reading and transferring a wrapped place" MojoSpec.Check.ElaborationDropRead (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropIndex "A subscript of a wrapped place" MojoSpec.Check.ElaborationDropIndex (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropFails "Failure transfer" MojoSpec.Check.ElaborationDropFails (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropBelow "The second-pass induction" MojoSpec.Check.ElaborationDropBelow (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropPlaces "The indices of a wrapped place" MojoSpec.Check.ElaborationDropPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropLeaves "Leaves of a wrapped expression" MojoSpec.Check.ElaborationDropLeaves (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropOperand "The form type of a wrapped operand" MojoSpec.Check.ElaborationDropOperand (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropUnary "Wrapped unary operations" MojoSpec.Check.ElaborationDropUnary (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropCopy "A wrapped explicit copy" MojoSpec.Check.ElaborationDropCopy (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropSubscript "Checking a wrapped index" MojoSpec.Check.ElaborationDropSubscript (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropIndexLists "A list literal as an index" MojoSpec.Check.ElaborationDropIndexLists (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropIndexFit "The `Int` fit of an assigned index" MojoSpec.Check.ElaborationDropIndexFit (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropIndexStep "The index step" MojoSpec.Check.ElaborationDropIndexStep (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropArgWraps "Wrapped call arguments" MojoSpec.Check.ElaborationDropArgWraps (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropArgs "Typing wrapped operands" MojoSpec.Check.ElaborationDropArgs (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDropPass "Passing a wrapped place" MojoSpec.Check.ElaborationDropPass (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationRootOperand "Last-use copies and unary operations" MojoSpec.Check.ElaborationRootOperand (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationCopyBlock "Last use in a sequence of copies" MojoSpec.Check.ElaborationCopyBlock (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationTempEnd "Filling and ending a generated origin cell" MojoSpec.Check.ElaborationTempEnd (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationManagedProgram "Rechecking programs with managed parameters" MojoSpec.Check.ElaborationManagedProgram (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationReceiverExit "The tests of a return, binding by binding" MojoSpec.Check.ElaborationReceiverExit (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationInitReceiver "The receiver of an initializer is never destroyed" MojoSpec.Check.ElaborationInitReceiver (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDeinitEntry "Destroying the fields of a destructor's receiver" MojoSpec.Check.ElaborationDeinitEntry (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDeinitBody "Destructors consisting of pass statements" MojoSpec.Check.ElaborationDeinitBody (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationReceiverAccepted "Structs of an accepted program" MojoSpec.Check.ElaborationReceiverAccepted (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationDeinitProgram "Rechecking programs with pass-only destructors" MojoSpec.Check.ElaborationDeinitProgram (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElaborationReceiverBodies "Initializers and destructors in the explicit program" MojoSpec.Check.ElaborationReceiverBodies (level := 1)}
