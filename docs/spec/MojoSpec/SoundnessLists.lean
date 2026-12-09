import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.ListValue
import MojoSpec.Soundness.ListLen
import MojoSpec.Soundness.ListIndex
import MojoSpec.Soundness.ListLenCheck
import MojoSpec.Soundness.ListIndexCheck
import MojoSpec.Soundness.ListLiteral
import MojoSpec.Soundness.ListDeclCheck
import MojoSpec.Soundness.ListUseGrammar

open Verso.Genre Manual
open MojoSpecSite

/-!
The sections of soundness on lists: the `List*` modules under
`MojoGrimoire.Soundness`, but the fragments and the `*Elab` modules.
A new section goes in reading order (`docs/decisions/spec.md#every-module-from-the-first`).
-/

#doc (Manual) "Soundness of lists" =>

{includeReadable "." MojoGrimoire.Soundness.ListValue "Values of list locals" MojoSpec.Soundness.ListValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListLen "The standard library's `len` of a list" MojoSpec.Soundness.ListLen (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListIndex "Locating an element of a list" MojoSpec.Soundness.ListIndex (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListLenCheck "Validating `len` of a list" MojoSpec.Soundness.ListLenCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListIndexCheck "Validating an element of a list" MojoSpec.Soundness.ListIndexCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListLiteral "List literals" MojoSpec.Soundness.ListLiteral (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListDeclCheck "Validating a list declaration" MojoSpec.Soundness.ListDeclCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListUseGrammar "List names in scalar expressions" MojoSpec.Soundness.ListUseGrammar (level := 1)}
