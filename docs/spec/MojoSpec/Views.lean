import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Core.ViewedLiterals
import MojoSpec.Parse.LiteralViews
import MojoSpec.Parse.LateLiterals
import MojoSpec.Parse.EmptyViews
import MojoSpec.Parse.ViewParts
import MojoSpec.Parse.StaticSpans
import MojoSpec.Check.ViewMethods
import MojoSpec.Check.OpenViews
import MojoSpec.Check.ViewParams
import MojoSpec.Check.RefusedLiterals
import MojoSpec.Check.ViewConversions
import MojoSpec.Check.BorrowedViews
import MojoSpec.Check.ViewAccess

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on views. It imports and includes the section of each
module of its area, in reading order, so that a new section changes only this
chapter (#525).
-/

#doc (Manual) "Views of a list" =>

A view shows a part of a list that it does not hold. This chapter says which values
are given where a view is expected, which methods a view has, what a parameter that
takes a view accepts, and what a view does to the list that it shows.

{includeReadable "." MojoGrimoire.Core.ViewedLiterals "Literals that a call views" MojoSpec.Core.ViewedLiterals (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LiteralViews "Literals where a view is expected" MojoSpec.Parse.LiteralViews (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LateLiterals "Literals passed as views" MojoSpec.Parse.LateLiterals (level := 1)}

{includeReadable "." MojoGrimoire.Parse.EmptyViews "Views of no elements" MojoSpec.Parse.EmptyViews (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ViewParts "The stored parts of a view" MojoSpec.Parse.ViewParts (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StaticSpans "The long name of StaticString" MojoSpec.Parse.StaticSpans (level := 1)}

{includeReadable "." MojoGrimoire.Check.ViewMethods "The methods of a view" MojoSpec.Check.ViewMethods (level := 1)}

{includeReadable "." MojoGrimoire.Check.OpenViews "Views that the caller decides about" MojoSpec.Check.OpenViews (level := 1)}

{includeReadable "." MojoGrimoire.Check.ViewParams "What a parameter that takes a view accepts" MojoSpec.Check.ViewParams (level := 1)}

{includeReadable "." MojoGrimoire.Check.RefusedLiterals "List literals given to a view taken by reference" MojoSpec.Check.RefusedLiterals (level := 1)}

{includeReadable "." MojoGrimoire.Check.ViewConversions "Views among overloads" MojoSpec.Check.ViewConversions (level := 1)}

{includeReadable "." MojoGrimoire.Check.BorrowedViews "Views among the operands of an operation" MojoSpec.Check.BorrowedViews (level := 1)}

{includeReadable "." MojoGrimoire.Check.ViewAccess "Views and the places they show" MojoSpec.Check.ViewAccess (level := 1)}
