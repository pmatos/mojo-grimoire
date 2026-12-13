import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.StructPlaces
import MojoSpec.Soundness.InitializerGrammar
import MojoSpec.Soundness.StructOperands
import MojoSpec.Soundness.StructValue
import MojoSpec.Soundness.StructConstruct
import MojoSpec.Soundness.StructRead
import MojoSpec.Soundness.StructReadCheck
import MojoSpec.Soundness.StructGrammar
import MojoSpec.Soundness.StructCall
import MojoSpec.Soundness.StructArgs
import MojoSpec.Soundness.ArgumentOrder
import MojoSpec.Soundness.StructEval
import MojoSpec.Soundness.StructArgCheck
import MojoSpec.Soundness.StructArgument
import MojoSpec.Soundness.StructCallCheck
import MojoSpec.Soundness.ReceiverShape
import MojoSpec.Soundness.InitializerValue
import MojoSpec.Soundness.ReceiverPath
import MojoSpec.Soundness.InitializerCall
import MojoSpec.Soundness.InitializerEntry
import MojoSpec.Soundness.InitializerFrame
import MojoSpec.Soundness.InitializerAtom
import MojoSpec.Soundness.InitializerConstructCheck
import MojoSpec.Soundness.InitializerConstruct
import MojoSpec.Soundness.InitializerAssignCheck
import MojoSpec.Soundness.InitializerWrite
import MojoSpec.Soundness.InitializerRead
import MojoSpec.Soundness.InitializerStore
import MojoSpec.Soundness.InitializerParamCheck
import MojoSpec.Soundness.InitializerEffectCheck
import MojoSpec.Soundness.InitializerSource
import MojoSpec.Soundness.InitializerRun
import MojoSpec.Soundness.InitializerFlow
import MojoSpec.Soundness.InitializerBody
import MojoSpec.Soundness.InitializerGrammarProof
import MojoSpec.Soundness.InitializerReplace
import MojoSpec.Soundness.InitializerReturn
import MojoSpec.Soundness.InitializerRecurCheck
import MojoSpec.Soundness.InitializerClear
import MojoSpec.Soundness.InitializerRecursion
import MojoSpec.Soundness.StructWrite
import MojoSpec.Soundness.StructEffect
import MojoSpec.Soundness.FieldExclusive
import MojoSpec.Soundness.FieldArguments
import MojoSpec.Soundness.FieldReturn
import MojoSpec.Soundness.FieldCall
import MojoSpec.Soundness.FieldPermissions
import MojoSpec.Soundness.FieldBody
import MojoSpec.Soundness.MixedCheck
import MojoSpec.Soundness.MixedArgs
import MojoSpec.Soundness.MixedCall

open Verso.Genre Manual
open MojoSpecSite

/-!
The sections of soundness on structs: the `Struct*` modules under
`MojoGrimoire.Soundness`, but the fragments, the soundness theorems and the
`*Elab` modules, and the modules on the receiver of an initializer
(`Initializer*` and `ReceiverPath`).
A new section goes in reading order (`docs/decisions/spec.md#every-module-from-the-first`).
-/

#doc (Manual) "Soundness of structs" =>

{includeReadable "." MojoGrimoire.Soundness.StructPlaces "Struct parameters and field paths" MojoSpec.Soundness.StructPlaces (level := 1)}
{includeReadable "." MojoGrimoire.Soundness.InitializerGrammar "Explicit initializers in the shared fragment" MojoSpec.Soundness.InitializerGrammar (level := 1)}
{includeReadable "." MojoGrimoire.Soundness.StructOperands "Scalar operands, fields, and struct constructions" MojoSpec.Soundness.StructOperands (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructValue "Whole values of structs" MojoSpec.Soundness.StructValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructConstruct "Building a struct from its fields" MojoSpec.Soundness.StructConstruct (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructRead "Reading the fields of a struct" MojoSpec.Soundness.StructRead (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructReadCheck "Validating a read of a field" MojoSpec.Soundness.StructReadCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructGrammar "Field reads by their parts" MojoSpec.Soundness.StructGrammar (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructCall "The temporaries of a call" MojoSpec.Soundness.StructCall (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructArgs "Borrowing lists and structs as arguments" MojoSpec.Soundness.StructArgs (level := 1)}
{includeReadable "." MojoGrimoire.Soundness.ArgumentOrder "Keeping arguments typed until their loads" MojoSpec.Soundness.ArgumentOrder (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructEval "Running field reads and constructions" MojoSpec.Soundness.StructEval (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructArgCheck "Validating a field read" MojoSpec.Soundness.StructArgCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructArgument "Validating an argument by its form" MojoSpec.Soundness.StructArgument (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructCallCheck "Validating a call once its callee is found" MojoSpec.Soundness.StructCallCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ReceiverShape "The shape of a receiver under construction" MojoSpec.Soundness.ReceiverShape (level := 1)}
{includeReadable "." MojoGrimoire.Soundness.InitializerValue "The receiver of an initializer" MojoSpec.Soundness.InitializerValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ReceiverPath "The receiver of an initializer and its uninitialized parts" MojoSpec.Soundness.ReceiverPath (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerCall "Construction by an explicit initializer" MojoSpec.Soundness.InitializerCall (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerEntry "Entry and exit of an explicit initializer" MojoSpec.Soundness.InitializerEntry (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerFrame "The parameters and receiver during construction" MojoSpec.Soundness.InitializerFrame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerAtom "Scalar values in an initializer" MojoSpec.Soundness.InitializerAtom (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerConstructCheck "Fieldwise construction in an initializer" MojoSpec.Soundness.InitializerConstructCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerConstruct "Read-only fieldwise construction" MojoSpec.Soundness.InitializerConstruct (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerAssignCheck "The type and effect of a receiver field assignment" MojoSpec.Soundness.InitializerAssignCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerWrite "Writing a receiver field" MojoSpec.Soundness.InitializerWrite (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerRead "Reading a receiver field" MojoSpec.Soundness.InitializerRead (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerStore "Changing scalar parameters during construction" MojoSpec.Soundness.InitializerStore (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerParamCheck "The receiver after a parameter assignment" MojoSpec.Soundness.InitializerParamCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerEffectCheck "Scalar operations during construction" MojoSpec.Soundness.InitializerEffectCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerSource "Expressions in initializer assignments and conditions" MojoSpec.Soundness.InitializerSource (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerRun "Executing a block during construction" MojoSpec.Soundness.InitializerRun (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerFlow "Receiver paths at branches and loops" MojoSpec.Soundness.InitializerFlow (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerBody "Completing a receiver by field assignments" MojoSpec.Soundness.InitializerBody (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerGrammarProof "From initializer syntax to the body rules" MojoSpec.Soundness.InitializerGrammarProof (level := 1)}
{includeReadable "." MojoGrimoire.Soundness.InitializerReplace "Replacing the receiver on return" MojoSpec.Soundness.InitializerReplace (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerReturn "The lifetime of a replaced receiver" MojoSpec.Soundness.InitializerReturn (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerRecurCheck "Arguments of a recursive construction" MojoSpec.Soundness.InitializerRecurCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerClear "Arguments after clearing the receiver" MojoSpec.Soundness.InitializerClear (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerRecursion "Returning a recursive construction" MojoSpec.Soundness.InitializerRecursion (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructWrite "Writing through a borrowed struct" MojoSpec.Soundness.StructWrite (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructEffect "Field writes as seen by the caller" MojoSpec.Soundness.StructEffect (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.FieldExclusive "Exclusivity of borrowed fields" MojoSpec.Soundness.FieldExclusive (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.FieldArguments "Passing checked field arguments" MojoSpec.Soundness.FieldArguments (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.FieldReturn "The caller’s writable paths" MojoSpec.Soundness.FieldReturn (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.FieldCall "Returning from a call on direct fields" MojoSpec.Soundness.FieldCall (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.FieldPermissions "Permission to pass on a borrow" MojoSpec.Soundness.FieldPermissions (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.FieldBody "Assignment through borrowed parameters" MojoSpec.Soundness.FieldBody (level := 1)}
{includeReadable "." MojoGrimoire.Soundness.MixedCheck "Checking field and expression arguments" MojoSpec.Soundness.MixedCheck (level := 1)}
{includeReadable "." MojoGrimoire.Soundness.MixedArgs "Delayed loads around a nested call" MojoSpec.Soundness.MixedArgs (level := 1)}
{includeReadable "." MojoGrimoire.Soundness.MixedCall "Calling through mutable field arguments" MojoSpec.Soundness.MixedCall (level := 1)}
