import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.ScalarElab
import MojoSpec.Soundness.ListElab
import MojoSpec.Soundness.ListIndexElab
import MojoSpec.Soundness.ListValueElab
import MojoSpec.Soundness.ValuePart
import MojoSpec.Soundness.DestroyPart
import MojoSpec.Soundness.Destructor
import MojoSpec.Soundness.DestroyOrder
import MojoSpec.Soundness.StructElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The sections of soundness on destruction: where it is placed, the `*Elab`
modules under `MojoGrimoire.Soundness`, and how values are destroyed, such
as `DestroyPart` and `Destructor`.
A new section goes in reading order (`docs/decisions/spec.md#every-module-from-the-first`).
-/

#doc (Manual) "Soundness of destruction" =>

{includeReadable "." MojoGrimoire.Soundness.ScalarElab "Destruction in scalar expressions" MojoSpec.Soundness.ScalarElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListElab "Destruction and list locals" MojoSpec.Soundness.ListElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListIndexElab "Destruction and elements of a list" MojoSpec.Soundness.ListIndexElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListValueElab "List values and explicit destruction" MojoSpec.Soundness.ListValueElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ValuePart "The parts of a value" MojoSpec.Soundness.ValuePart (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.DestroyPart "Destroying places" MojoSpec.Soundness.DestroyPart (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Destructor "Running destructors" MojoSpec.Soundness.Destructor (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.DestroyOrder "The order of destruction" MojoSpec.Soundness.DestroyOrder (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructElab "Field reads and constructions keep their form" MojoSpec.Soundness.StructElab (level := 1)}
