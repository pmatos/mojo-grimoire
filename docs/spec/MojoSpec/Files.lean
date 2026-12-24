import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.ImportForms
import MojoSpec.Parse.ModuleFiles
import MojoSpec.Parse.ModuleItems
import MojoSpec.Parse.ModuleNames
import MojoSpec.Parse.ModuleScopes
import MojoSpec.Parse.ModuleRename
import MojoSpec.Parse.ModuleMembers
import MojoSpec.Parse.JoinedFiles

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on programs of several files. It imports and includes the section
of each module of its area, in reading order, so that a new section changes
only this chapter (#525).
-/

#doc (Manual) "Programs of several files" =>

A program can be written in several files, which import names from each other.
This chapter says which files belong to a program, what each name in them
stands for, and which program in one file means the same. The other chapters
speak of that one.

{includeReadable "." MojoGrimoire.Parse.ImportForms "The forms of an import" MojoSpec.Parse.ImportForms (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleFiles "The files of a program" MojoSpec.Parse.ModuleFiles (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleItems "The declarations of a file" MojoSpec.Parse.ModuleItems (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleNames "The names of a module" MojoSpec.Parse.ModuleNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleScopes "Names inside a declaration" MojoSpec.Parse.ModuleScopes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleRename "What each statement binds" MojoSpec.Parse.ModuleRename (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleMembers "The members that a program needs" MojoSpec.Parse.ModuleMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.JoinedFiles "A program of several files" MojoSpec.Parse.JoinedFiles (level := 1)}
