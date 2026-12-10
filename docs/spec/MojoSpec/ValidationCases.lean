import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Check.EnvCases
import MojoSpec.Check.ProgramCases
import MojoSpec.Check.PlaceCases
import MojoSpec.Check.ArgCases
import MojoSpec.Check.StmtCases
import MojoSpec.Check.CallCases
import MojoSpec.Check.PrintCases
import MojoSpec.Check.ElementRead
import MojoSpec.Check.RefReads
import MojoSpec.Check.RefWrites
import MojoSpec.Check.RefPassing
import MojoSpec.Check.ListElementWrite
import MojoSpec.Check.ListMethods
import MojoSpec.Check.InitializerCases
import MojoSpec.Check.InitializerPaths

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validation, case by case" =>

The rules of validation, restated one case or one kind of input at a
time. The cases cover program tables, places, arguments, calls and
expressions, including reads and writes of list elements, list method
calls, reads of reference variables, writes and `mut` arguments through
reference variables, and the fields and uninitialized parts of a struct
being built.
The soundness of each fragment rests on these cases.


{includeReadable "." MojoGrimoire.Check.EnvCases "The tables of a program, case by case" MojoSpec.Check.EnvCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.ProgramCases "A program's checks, case by case" MojoSpec.Check.ProgramCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.PlaceCases "Places, case by case" MojoSpec.Check.PlaceCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.ArgCases "Arguments, case by case" MojoSpec.Check.ArgCases (level := 1)}
{includeReadable "." MojoGrimoire.Check.StmtCases "Statements, case by case" MojoSpec.Check.StmtCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.CallCases "Calls and expressions, case by case" MojoSpec.Check.CallCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.PrintCases "Print, case by case" MojoSpec.Check.PrintCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElementRead "Reading an element of a list variable" MojoSpec.Check.ElementRead (level := 1)}

{includeReadable "." MojoGrimoire.Check.RefReads "Reads through a reference variable" MojoSpec.Check.RefReads (level := 1)}

{includeReadable "." MojoGrimoire.Check.RefWrites "Writes through a reference variable" MojoSpec.Check.RefWrites (level := 1)}

{includeReadable "." MojoGrimoire.Check.RefPassing "Passing a reference variable `mut`" MojoSpec.Check.RefPassing (level := 1)}

{includeReadable "." MojoGrimoire.Check.ListElementWrite "Writing an element of a list variable" MojoSpec.Check.ListElementWrite (level := 1)}

{includeReadable "." MojoGrimoire.Check.ListMethods "The validity of list method calls" MojoSpec.Check.ListMethods (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerCases "The fields of an accepted struct" MojoSpec.Check.InitializerCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerPaths "Uninitialized parts and assignments to parts" MojoSpec.Check.InitializerPaths (level := 1)}
