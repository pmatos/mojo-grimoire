import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.Statement
import MojoSpec.Soundness.ListFragment
import MojoSpec.Soundness.ListFragmentV2
import MojoSpec.Soundness.Source
import MojoSpec.Soundness.ScalarParamState
import MojoSpec.Soundness.ScalarFunctions
import MojoSpec.Soundness.ListFunctionsV2
import MojoSpec.Soundness.StructFragment
import MojoSpec.Soundness.StructFunctions
import MojoSpec.Soundness.StructInitializerV1
import MojoSpec.Soundness.StructFunctionsV1
import MojoSpec.Soundness.StructFunctionsV1Proof
import MojoSpec.Soundness.ScalarMain

open Verso.Genre Manual
open MojoSpecSite

/-!
The chapter on soundness: the statement, the fragments and the soundness
theorem of each. The other sections of `MojoGrimoire.Soundness` are in the
chapter of their area, `MojoSpec/Soundness<Area>.lean`, which
`MojoSpec.lean` includes after this one, so that a new section changes only
the chapter of its area (#525, `docs/decisions/spec.md#every-module-from-the-first`).
-/

#doc (Manual) "Soundness" =>

Soundness states what validation guarantees about execution: a run of a
valid program never gets stuck. It ends, runs out of steps, or stops with
one of the errors that execution defines. The statement is made for one
fragment of the language at a time, and so far it is proved for the
fragments below.

{includeReadable "." MojoGrimoire.Soundness.Statement "The statement" MojoSpec.Soundness.Statement (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListFragment "The first version of the fragment of list locals" MojoSpec.Soundness.ListFragment (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListFragmentV2 "Reading and changing the elements of a list local" MojoSpec.Soundness.ListFragmentV2 (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Source "Soundness of accepted source programs" MojoSpec.Soundness.Source (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarParamState "Binding scalar, list and struct parameters" MojoSpec.Soundness.ScalarParamState (level := 1)}
{includeReadable "." MojoGrimoire.Soundness.ScalarFunctions "Soundness for programs of functions with struct parameters" MojoSpec.Soundness.ScalarFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListFunctionsV2 "Soundness of reading and changing list elements" MojoSpec.Soundness.ListFunctionsV2 (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructFragment "The fragment of functions with struct parameters" MojoSpec.Soundness.StructFragment (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructFunctions "Soundness of read-only struct parameters" MojoSpec.Soundness.StructFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructInitializerV1 "Building a struct with an explicit initializer" MojoSpec.Soundness.StructInitializerV1 (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructFunctionsV1 "Forwarding borrows and calling initializers" MojoSpec.Soundness.StructFunctionsV1 (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructFunctionsV1Proof "Soundness of forwarding and explicit initialization" MojoSpec.Soundness.StructFunctionsV1Proof (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarMain "Soundness for integer and Boolean programs" MojoSpec.Soundness.ScalarMain (level := 1)}
