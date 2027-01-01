import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.ImportForms
import MojoSpec.Parse.ImportDecorators
import MojoSpec.Parse.ModuleFiles
import MojoSpec.Parse.ModuleItems
import MojoSpec.Parse.LibraryNames
import MojoSpec.Parse.ModuleNames
import MojoSpec.Parse.ModuleScopes
import MojoSpec.Parse.ShownExtensions
import MojoSpec.Parse.ModuleUses
import MojoSpec.Parse.ModuleRename
import MojoSpec.Parse.OwnNames
import MojoSpec.Parse.ModuleMembers
import MojoSpec.Parse.JoinedMain
import MojoSpec.Parse.JoinedFiles

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on programs of several files. It imports and includes the section
of each module of its area, in reading order, so that a new section changes only
this chapter (#525).
-/

#doc (Manual) "Programs of several files" =>

A program can be written in several files. An `import` takes names from another
file, a package or the standard library, and a file runs nothing by itself.

This chapter says which file an import names, what a file declares, and what each
name in it stands for. The files are then joined into one program, in which every
declaration has a name of its own, and the later chapters say what that program
means. A program of one file that declares a name again is read in the same way.

{includeReadable "." MojoGrimoire.Parse.ImportForms "The forms of an import" MojoSpec.Parse.ImportForms (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ImportDecorators "Decorators before an import" MojoSpec.Parse.ImportDecorators (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleFiles "The files of a program" MojoSpec.Parse.ModuleFiles (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleItems "The declarations of a file" MojoSpec.Parse.ModuleItems (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryNames "The names of the library" MojoSpec.Parse.LibraryNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleNames "The names of a module" MojoSpec.Parse.ModuleNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleScopes "Names inside a declaration" MojoSpec.Parse.ModuleScopes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ShownExtensions "Which file sees the extensions of the library" MojoSpec.Parse.ShownExtensions (level := 1)}
{includeReadable "." MojoGrimoire.Parse.ModuleUses "The names in an expression" MojoSpec.Parse.ModuleUses (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleRename "What each statement binds" MojoSpec.Parse.ModuleRename (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OwnNames "Names declared again in one file" MojoSpec.Parse.OwnNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleMembers "The members that a program needs" MojoSpec.Parse.ModuleMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.JoinedMain "The main file of a program" MojoSpec.Parse.JoinedMain (level := 1)}

{includeReadable "." MojoGrimoire.Parse.JoinedFiles "A program of several files" MojoSpec.Parse.JoinedFiles (level := 1)}
