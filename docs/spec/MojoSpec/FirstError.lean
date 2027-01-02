import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.FileScope
import MojoSpec.Parse.Pieces
import MojoSpec.Parse.CutStatement
import MojoSpec.Parse.Cut
import MojoSpec.Parse.FirstError
import MojoSpec.Check.ElemOrder
import MojoSpec.Check.TypedAhead
import MojoSpec.Check.CheckTurns

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on the first error of a file. It imports and includes the section of
each module of its area, in reading order, so that a new section changes only
this chapter (#525).
-/

#doc (Manual) "The first error of a file" =>

An invalid file has one first error, which is the one that is reported. Syntax
and types are not looked at one after the other. The lines at file scope come
first. Then the declarations are read in an order of their own, statement by
statement, and each statement has its types checked before the next is read. So
an error of types can come before a syntax error that stands further down.

Within one statement, the errors of a call's arguments have an order
(`MojoGrimoire.Check.ArgOrder`), and so have those of a literal's elements.

{includeReadable "." MojoGrimoire.Parse.FileScope "Errors at file scope" MojoSpec.Parse.FileScope (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Pieces "The declarations of a file" MojoSpec.Parse.Pieces (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CutStatement "A body cut at a statement" MojoSpec.Parse.CutStatement (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Cut "The place of a syntax error" MojoSpec.Parse.Cut (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FirstError "Which error comes first" MojoSpec.Parse.FirstError (level := 1)}

{includeReadable "." MojoGrimoire.Check.TypedAhead "What a call types first" MojoSpec.Check.TypedAhead (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElemOrder "The order of a literal's errors" MojoSpec.Check.ElemOrder (level := 1)}

{includeReadable "." MojoGrimoire.Check.CheckTurns "When compile-time code is checked" MojoSpec.Check.CheckTurns (level := 1)}
