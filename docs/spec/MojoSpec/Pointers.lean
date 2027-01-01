import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Core.IndexExpr
import MojoSpec.Check.PointerTypes
import MojoSpec.Check.AnyOrigins
import MojoSpec.Check.PointerConvert
import MojoSpec.Check.IndexCalls
import MojoSpec.Check.OriginIndex
import MojoSpec.Check.WrittenOrigins
import MojoSpec.Check.HeldCalls
import MojoSpec.Parse.HeldStructs
import MojoSpec.Parse.UngivenOrigins
import MojoSpec.Check.PointerMethods
import MojoSpec.Check.PointerParameters
import MojoSpec.Check.PointerPlaces
import MojoSpec.Check.PointerValid
import MojoSpec.Check.PointerUse
import MojoSpec.Check.DictVisits
import MojoSpec.Check.PointerCalls
import MojoSpec.Check.SharedOrigin
import MojoSpec.Check.OwnedOrigin
import MojoSpec.Parse.OriginValues
import MojoSpec.Parse.LibraryOrigins
import MojoSpec.Parse.ManagedMemory

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on pointers. It imports and includes the section of each
module of its area, in reading order, so that a new section changes only this
chapter (#525).
-/

#doc (Manual) "Pointers and origins" =>

The type of a pointer names its origin, the places that it may lead to. This chapter
says how a signature names origins, how a call finds them, which methods a pointer
has, and until when it is valid.

{includeReadable "." MojoGrimoire.Core.IndexExpr "Indexes in origins" MojoSpec.Core.IndexExpr (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OriginValues "Expressions in an origin" MojoSpec.Parse.OriginValues (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerTypes "Origins in a signature" MojoSpec.Check.PointerTypes (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerConvert "Conversion of pointers" MojoSpec.Check.PointerConvert (level := 1)}

{includeReadable "." MojoGrimoire.Check.IndexCalls "Calls in the index of an origin" MojoSpec.Check.IndexCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.OriginIndex "The index in an origin" MojoSpec.Check.OriginIndex (level := 1)}

{includeReadable "." MojoGrimoire.Check.WrittenOrigins "What is no origin" MojoSpec.Check.WrittenOrigins (level := 1)}

{includeReadable "." MojoGrimoire.Parse.HeldStructs "The syntax of the origins of a struct" MojoSpec.Parse.HeldStructs (level := 1)}

{includeReadable "." MojoGrimoire.Parse.UngivenOrigins "Origins that no argument gives" MojoSpec.Parse.UngivenOrigins (level := 1)}

{includeReadable "." MojoGrimoire.Check.HeldCalls "Static methods and origins" MojoSpec.Check.HeldCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerMethods "The methods of a pointer" MojoSpec.Check.PointerMethods (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerParameters "Arguments by name for the methods of a pointer" MojoSpec.Check.PointerParameters (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerPlaces "The origin of a place" MojoSpec.Check.PointerPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Check.AnyOrigins "Types that name any origin" MojoSpec.Check.AnyOrigins (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerValid "When a pointer is valid" MojoSpec.Check.PointerValid (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerUse "Pointers among the variables in scope" MojoSpec.Check.PointerUse (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerCalls "What a call may change through a pointer" MojoSpec.Check.PointerCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.DictVisits "Loops over a dictionary" MojoSpec.Check.DictVisits (level := 1)}

{includeReadable "." MojoGrimoire.Check.SharedOrigin "Parameters with an origin of their own" MojoSpec.Check.SharedOrigin (level := 1)}

{includeReadable "." MojoGrimoire.Check.OwnedOrigin "A var parameter in an origin" MojoSpec.Check.OwnedOrigin (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryOrigins "Origins in the types of library functions" MojoSpec.Parse.LibraryOrigins (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ManagedMemory "Memory that is given back by itself" MojoSpec.Parse.ManagedMemory (level := 1)}
