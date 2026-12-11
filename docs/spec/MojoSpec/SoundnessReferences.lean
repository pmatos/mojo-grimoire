import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.RefPlaces
import MojoSpec.Soundness.RefOrigins
import MojoSpec.Soundness.RefScope
import MojoSpec.Soundness.RefRoot
import MojoSpec.Soundness.RefScalars
import MojoSpec.Soundness.RefRead
import MojoSpec.Soundness.RefAssignEntry
import MojoSpec.Soundness.RefAssignScalar
import MojoSpec.Soundness.RefPush
import MojoSpec.Soundness.RefDeclCheck
import MojoSpec.Soundness.RefWrite

open Verso.Genre Manual
open MojoSpecSite

/-!
The sections of soundness on references: the `Ref*` modules under
`MojoGrimoire.Soundness`.
A new section goes in reading order (`docs/decisions/spec.md#every-module-from-the-first`).
-/

#doc (Manual) "Soundness of references" =>

{includeReadable "." MojoGrimoire.Soundness.RefPlaces "The references that places locate" MojoSpec.Soundness.RefPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefOrigins "References point into their origins" MojoSpec.Soundness.RefOrigins (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefScope "References when a scope ends" MojoSpec.Soundness.RefScope (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefRoot "Where a reference points in the frame" MojoSpec.Soundness.RefRoot (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefScalars "Reads and writes through references to scalars" MojoSpec.Soundness.RefScalars (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefRead "Reading through a reference in the frame" MojoSpec.Soundness.RefRead (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefAssignEntry "A write through a reference starts from a value" MojoSpec.Soundness.RefAssignEntry (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefAssignScalar "A write through a reference from a scalar expression" MojoSpec.Soundness.RefAssignScalar (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefPush "Binding a reference keeps the frame" MojoSpec.Soundness.RefPush (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefDeclCheck "Validated reference bindings run" MojoSpec.Soundness.RefDeclCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefWrite "Writing through a reference in the frame" MojoSpec.Soundness.RefWrite (level := 1)}
