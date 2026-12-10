import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.RefPlaces
import MojoSpec.Soundness.RefOrigins
import MojoSpec.Soundness.RefScope
import MojoSpec.Soundness.RefScalars
import MojoSpec.Soundness.RefAssignEntry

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

{includeReadable "." MojoGrimoire.Soundness.RefScalars "Reads and writes through references to scalars" MojoSpec.Soundness.RefScalars (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefAssignEntry "A write through a reference starts from a value" MojoSpec.Soundness.RefAssignEntry (level := 1)}
