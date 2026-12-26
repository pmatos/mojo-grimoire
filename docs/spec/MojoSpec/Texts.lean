import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Check.TextOps
import MojoSpec.Check.TextViewOps
import MojoSpec.Check.TextPieces
import MojoSpec.Check.TextIters
import MojoSpec.Check.TextGather
import MojoSpec.Check.CodepointMembers
import MojoSpec.Check.TextArgCode
import MojoSpec.Check.SpanMembers
import MojoSpec.Check.String
import MojoSpec.Check.ForeignTexts
import MojoSpec.Parse.TemplateHoles
import MojoSpec.Parse.TemplateParts
import MojoSpec.Parse.TemplateTypes
import MojoSpec.Parse.TemplateValues
import MojoSpec.Core.TextTemplate
import MojoSpec.Core.TextSplit
import MojoSpec.Core.TextConstants
import MojoSpec.Core.TextSearch
import MojoSpec.Core.StringFormat
import MojoSpec.Core.TextNumbers
import MojoSpec.Core.TextPieces
import MojoSpec.Core.TextBytes

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on the operations on texts. It imports and includes the section
of each module of its area, in reading order, so that a new section changes
only this chapter (#525).
-/

#doc (Manual) "Operations on texts" =>

A text is a `String`, a literal, or a view of a part of one. This chapter
gives the operations and methods of texts and characters: which arguments each
one takes, and the type of its result.

{includeReadable "." MojoGrimoire.Check.TextOps "Operations that read a text" MojoSpec.Check.TextOps (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextNumbers "Numbers read from text" MojoSpec.Core.TextNumbers (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextPieces "The pieces of a number" MojoSpec.Core.TextPieces (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextBytes "Text read from bytes" MojoSpec.Core.TextBytes (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextViewOps "Operations that give a view of a text" MojoSpec.Check.TextViewOps (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextPieces "Operations that cut a text" MojoSpec.Check.TextPieces (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextIters "Iterators over a text" MojoSpec.Check.TextIters (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextGather "Lists of views" MojoSpec.Check.TextGather (level := 1)}

{includeReadable "." MojoGrimoire.Check.CodepointMembers "Members of a codepoint" MojoSpec.Check.CodepointMembers (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextArgCode "The arguments of a writer of text" MojoSpec.Check.TextArgCode (level := 1)}

{includeReadable "." MojoGrimoire.Check.SpanMembers "Members of a view of a text" MojoSpec.Check.SpanMembers (level := 1)}

{includeReadable "." MojoGrimoire.Check.String "Signatures of String operations" MojoSpec.Check.String (level := 1)}

{includeReadable "." MojoGrimoire.Check.ForeignTexts "Operations on texts for C" MojoSpec.Check.ForeignTexts (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TemplateParts "What a t-string writes" MojoSpec.Parse.TemplateParts (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TemplateTypes "The types of t-strings" MojoSpec.Parse.TemplateTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TemplateValues "T-strings as values" MojoSpec.Parse.TemplateValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TemplateHoles "Values that a t-string refers to" MojoSpec.Parse.TemplateHoles (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextTemplate "T-strings" MojoSpec.Core.TextTemplate (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextSplit "Cutting a text" MojoSpec.Core.TextSplit (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextConstants "The numbers of a text" MojoSpec.Core.TextConstants (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextSearch "What a text holds" MojoSpec.Core.TextSearch (level := 1)}

{includeReadable "." MojoGrimoire.Core.StringFormat "String templates" MojoSpec.Core.StringFormat (level := 1)}
