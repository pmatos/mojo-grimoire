import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.StructOperands
import MojoSpec.Soundness.StructValue
import MojoSpec.Soundness.StructConstruct
import MojoSpec.Soundness.StructRead
import MojoSpec.Soundness.StructReadCheck
import MojoSpec.Soundness.StructGrammar
import MojoSpec.Soundness.StructCall
import MojoSpec.Soundness.StructArgs
import MojoSpec.Soundness.StructEval
import MojoSpec.Soundness.StructArgCheck
import MojoSpec.Soundness.StructArgument
import MojoSpec.Soundness.StructCallCheck
import MojoSpec.Soundness.InitializerValue
import MojoSpec.Soundness.ReceiverPath
import MojoSpec.Soundness.InitializerCall

open Verso.Genre Manual
open MojoSpecSite

/-!
The sections of soundness on structs: the `Struct*` modules under
`MojoGrimoire.Soundness`, but the fragments, the soundness theorems and the
`*Elab` modules, and the modules on the receiver of an initializer
(`InitializerValue`, `ReceiverPath`, `InitializerCall`).
A new section goes in reading order (`docs/decisions/spec.md#every-module-from-the-first`).
-/

#doc (Manual) "Soundness of structs" =>

{includeReadable "." MojoGrimoire.Soundness.StructOperands "Scalar operands, fields, and struct constructions" MojoSpec.Soundness.StructOperands (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructValue "Whole values of structs" MojoSpec.Soundness.StructValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructConstruct "Building a struct from its fields" MojoSpec.Soundness.StructConstruct (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructRead "Reading the fields of a struct" MojoSpec.Soundness.StructRead (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructReadCheck "Validating a read of a field" MojoSpec.Soundness.StructReadCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructGrammar "Field reads by their parts" MojoSpec.Soundness.StructGrammar (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructCall "The temporaries of a call" MojoSpec.Soundness.StructCall (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructArgs "Passing a place or construction to a struct parameter" MojoSpec.Soundness.StructArgs (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructEval "Running field reads and constructions" MojoSpec.Soundness.StructEval (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructArgCheck "Validating a field read" MojoSpec.Soundness.StructArgCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructArgument "Validating an argument by its form" MojoSpec.Soundness.StructArgument (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructCallCheck "Validating a call once its callee is found" MojoSpec.Soundness.StructCallCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerValue "The receiver of an initializer" MojoSpec.Soundness.InitializerValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ReceiverPath "The receiver of an initializer and its uninitialized parts" MojoSpec.Soundness.ReceiverPath (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.InitializerCall "Construction by an explicit initializer" MojoSpec.Soundness.InitializerCall (level := 1)}
