import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.WriteTo
import MojoSpec.Parse.Writers
import MojoSpec.Check.Printable
import MojoSpec.Check.WriteCalls
import MojoSpec.Parse.WriterCalls
import MojoSpec.Parse.Representation
import MojoSpec.Interp.Writers

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on writing values as text. It imports and includes the section of
each module of its area, in reading order, so that a new section changes only
this chapter (#525).
-/

#doc (Manual) "Writing values as text" =>

A value that can be written gives its text to a writer, piece by piece, and
`print`, `String` and `repr` each bring a writer of their own. A struct may say
how it is written, and a program may declare writers. This chapter says which
values can be written, what each gives a writer, and how often a `String` asks
for it.

{includeReadable "." MojoGrimoire.Parse.WriteTo "Writer and hasher parameters" MojoSpec.Parse.WriteTo (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Writers "The writers of structs" MojoSpec.Parse.Writers (level := 1)}

{includeReadable "." MojoGrimoire.Check.Printable "Printable types" MojoSpec.Check.Printable (level := 1)}

{includeReadable "." MojoGrimoire.Check.WriteCalls "Operations that write" MojoSpec.Check.WriteCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.WriterCalls "Calls that write" MojoSpec.Parse.WriterCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Representation "Representations" MojoSpec.Parse.Representation (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Writers "Writers" MojoSpec.Interp.Writers (level := 1)}
