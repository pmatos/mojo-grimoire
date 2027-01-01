import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Core.Extension
import MojoSpec.Parse.ExtensionMethods
import MojoSpec.Parse.LibraryClashes
import MojoSpec.Parse.Extensions
import MojoSpec.Parse.ExtensionViews
import MojoSpec.Parse.ExtensionMembers
import MojoSpec.Parse.JoinedExtensions
import MojoSpec.Core.LibraryExtension
import MojoSpec.Parse.LibraryExtensions
import MojoSpec.Parse.StructNames
import MojoSpec.Comptime.StructBrackets
import MojoSpec.Comptime.GivenTraits
import MojoSpec.Comptime.Lookups
import MojoSpec.Comptime.GivenMembers
import MojoSpec.Comptime.SeenMembers
import MojoSpec.Comptime.LibraryMembers
import MojoSpec.Comptime.FreeMembers

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on extensions of a struct. It imports and includes the section of each module of
its area, in reading order.
-/

#doc (Manual) "Extensions of a struct" =>

An extension, `__extension P:`, adds members to a struct that is declared elsewhere, in the same file, in
another one or in the library. It can also make the struct conform to traits.

An extension stays a declaration of its own. What a body sees of it depends on the file of the body,
its members are checked by the rules of functions outside a struct, and a trait that it
gives holds only in some places. This chapter says which.

{includeReadable "." MojoGrimoire.Core.Extension "What an extension is" MojoSpec.Core.Extension (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ExtensionMethods "The methods of an extension" MojoSpec.Parse.ExtensionMethods (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StructNames "The names that a struct declares" MojoSpec.Parse.StructNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryClashes "Clashes with a type of the library" MojoSpec.Parse.LibraryClashes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Extensions "The extensions of a file" MojoSpec.Parse.Extensions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ExtensionViews "Which extensions a use sees" MojoSpec.Parse.ExtensionViews (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ExtensionMembers "The members that a use finds" MojoSpec.Parse.ExtensionMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.JoinedExtensions "A program with its extensions" MojoSpec.Parse.JoinedExtensions (level := 1)}

{includeReadable "." MojoGrimoire.Core.LibraryExtension "Extensions of the types of the library" MojoSpec.Core.LibraryExtension (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryExtensions "Members of the types of the library" MojoSpec.Parse.LibraryExtensions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.StructBrackets "Parameters with a name of the struct's" MojoSpec.Comptime.StructBrackets (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.GivenTraits "Traits from an extension" MojoSpec.Comptime.GivenTraits (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Lookups "What looks up a member" MojoSpec.Comptime.Lookups (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.GivenMembers "What a trait from an extension needs" MojoSpec.Comptime.GivenMembers (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.SeenMembers "The member that a use means" MojoSpec.Comptime.SeenMembers (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LibraryMembers "Uses of members of the library's types" MojoSpec.Comptime.LibraryMembers (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.FreeMembers "Members without a receiver" MojoSpec.Comptime.FreeMembers (level := 1)}
