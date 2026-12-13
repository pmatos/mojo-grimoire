import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Check.EnvCases
import MojoSpec.Check.ProgramCases
import MojoSpec.Check.PlaceCases
import MojoSpec.Check.ArgCases
import MojoSpec.Check.ArgOrderFacts
import MojoSpec.Check.StmtCases
import MojoSpec.Check.CallCases
import MojoSpec.Check.CallCleanupCases
import MojoSpec.Check.PrintCases
import MojoSpec.Check.ElementRead
import MojoSpec.Check.RefReads
import MojoSpec.Check.RefWrites
import MojoSpec.Check.RefPassing
import MojoSpec.Check.ListElementWrite
import MojoSpec.Check.FieldPassing
import MojoSpec.Check.ListPassing
import MojoSpec.Check.ListRecheck
import MojoSpec.Check.ListMethods
import MojoSpec.Check.InitializerCases
import MojoSpec.Check.InitializerPaths
import MojoSpec.Check.InitializerEntry
import MojoSpec.Check.InitializerParam
import MojoSpec.Check.InitializerAssign
import MojoSpec.Check.InitializerControl
import MojoSpec.Check.InitializerLifetime
import MojoSpec.Check.InitializerReturn
import MojoSpec.Check.KeepVars
import MojoSpec.Check.KeepProbes
import MojoSpec.Check.KeepPlain
import MojoSpec.Check.KeepReads
import MojoSpec.Check.KeepOps
import MojoSpec.Check.KeepCompare
import MojoSpec.Check.KeepSteps
import MojoSpec.Check.KeepExpr
import MojoSpec.Check.KeepBranches
import MojoSpec.Check.KeepStmt
import MojoSpec.Check.KeepSimple
import MojoSpec.Check.KeepNames
import MojoSpec.Check.KeepBlock
import MojoSpec.Check.KeepFragments
import MojoSpec.Check.KeepFragmentStmts

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validation, case by case" =>

The rules of validation, restated one case or one kind of input at a
time. The cases cover program tables, places, arguments, calls and
expressions, including reads and writes of list elements, list method
calls, reads of reference variables, writes and `mut` arguments through
reference variables, and the fields and uninitialized parts of a struct
being built, and then what validating a statement keeps of a variable it
does not write.
The soundness of each fragment rests on these cases.


{includeReadable "." MojoGrimoire.Check.EnvCases "The tables of a program, case by case" MojoSpec.Check.EnvCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.ProgramCases "A program's checks, case by case" MojoSpec.Check.ProgramCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.PlaceCases "Places, case by case" MojoSpec.Check.PlaceCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.ArgCases "Arguments, case by case" MojoSpec.Check.ArgCases (level := 1)}
{includeReadable "." MojoGrimoire.Check.ArgOrderFacts "The order of a call's errors accepts the same programs" MojoSpec.Check.ArgOrderFacts (level := 1)}
{includeReadable "." MojoGrimoire.Check.StmtCases "Statements, case by case" MojoSpec.Check.StmtCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.CallCases "Calls and expressions, case by case" MojoSpec.Check.CallCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.CallCleanupCases "Expression destructions and deferred getters" MojoSpec.Check.CallCleanupCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.PrintCases "Print, case by case" MojoSpec.Check.PrintCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.ElementRead "Reading an element of a list variable" MojoSpec.Check.ElementRead (level := 1)}

{includeReadable "." MojoGrimoire.Check.RefReads "Reads through a reference variable" MojoSpec.Check.RefReads (level := 1)}

{includeReadable "." MojoGrimoire.Check.RefWrites "Writes through a reference variable" MojoSpec.Check.RefWrites (level := 1)}

{includeReadable "." MojoGrimoire.Check.RefPassing "Passing a reference variable `mut`" MojoSpec.Check.RefPassing (level := 1)}

{includeReadable "." MojoGrimoire.Check.ListElementWrite "Writing an element of a list variable" MojoSpec.Check.ListElementWrite (level := 1)}

{includeReadable "." MojoGrimoire.Check.FieldPassing "Borrowing parts of a variable" MojoSpec.Check.FieldPassing (level := 1)}

{includeReadable "." MojoGrimoire.Check.ListPassing "Borrowing a list and its elements" MojoSpec.Check.ListPassing (level := 1)}

{includeReadable "." MojoGrimoire.Check.ListRecheck "Keeping a list element valid" MojoSpec.Check.ListRecheck (level := 1)}

{includeReadable "." MojoGrimoire.Check.ListMethods "The validity of list method calls" MojoSpec.Check.ListMethods (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerCases "The fields of an accepted struct" MojoSpec.Check.InitializerCases (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerPaths "Uninitialized parts and assignments to parts" MojoSpec.Check.InitializerPaths (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerEntry "Validation of an explicit initializer" MojoSpec.Check.InitializerEntry (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerParam "Assignment to a mutable parameter" MojoSpec.Check.InitializerParam (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerAssign "Assignment to a receiver field" MojoSpec.Check.InitializerAssign (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerControl "Control flow during initialization" MojoSpec.Check.InitializerControl (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerLifetime "Ending the receiver’s lifetime during initialization" MojoSpec.Check.InitializerLifetime (level := 1)}

{includeReadable "." MojoGrimoire.Check.InitializerReturn "Returning a replacement receiver" MojoSpec.Check.InitializerReturn (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepVars "Steps that keep the variables" MojoSpec.Check.KeepVars (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepProbes "Probes that read the state" MojoSpec.Check.KeepProbes (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepPlain "Plain operands" MojoSpec.Check.KeepPlain (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepReads "Checks that read the state" MojoSpec.Check.KeepReads (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepOps "Operators keep the variables" MojoSpec.Check.KeepOps (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepCompare "Comparisons and operators that read the state" MojoSpec.Check.KeepCompare (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepSteps "Indices, operators and calls keep the variables" MojoSpec.Check.KeepSteps (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepExpr "Plain expressions keep the variables" MojoSpec.Check.KeepExpr (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepBranches "Conditionals and loops keep a variable" MojoSpec.Check.KeepBranches (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepStmt "What a step keeps of one variable" MojoSpec.Check.KeepStmt (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepSimple "Simple statements keep the other variables" MojoSpec.Check.KeepSimple (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepNames "Statements and scopes keep a variable" MojoSpec.Check.KeepNames (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepBlock "Plain blocks keep a variable" MojoSpec.Check.KeepBlock (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepFragments "The operands of the fragments are plain" MojoSpec.Check.KeepFragments (level := 1)}

{includeReadable "." MojoGrimoire.Check.KeepFragmentStmts "The statements of the fragments are plain" MojoSpec.Check.KeepFragmentStmts (level := 1)}
