import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Check.Elaboration

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable section of the check that compares a program with its
explicit form. It continues the chapter on validation, whose own file
keeps the sections of the checks themselves, so that each stays within the
file-size budget.
-/

#doc (Manual) "The explicit form" =>

The check that compares a program with its explicit form.

{includeReadable "." MojoGrimoire.Check.Elaboration "Checking source and explicit code" MojoSpec.Check.Elaboration (level := 1)}
