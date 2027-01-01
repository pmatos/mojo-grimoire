import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Core.Philox
import MojoSpec.Core.SystemPlaces
import MojoSpec.Core.Pipes
import MojoSpec.Core.System
import MojoSpec.Core.OpenFiles
import MojoSpec.Core.ThreadOrder
import MojoSpec.Core.Directories
import MojoSpec.Core.Links
import MojoSpec.Core.FileText
import MojoSpec.Core.PathText
import MojoSpec.Interp.Value
import MojoSpec.Interp.Machine
import MojoSpec.Interp.Surroundings
import MojoSpec.Interp.Pausing
import MojoSpec.Interp.Turn
import MojoSpec.Core.Marks
import MojoSpec.Interp.Marks
import MojoSpec.Interp.InitReturns
import MojoSpec.Interp.Races
import MojoSpec.Interp.ThreadNews
import MojoSpec.Interp.Threads
import MojoSpec.Interp.FloatOperators
import MojoSpec.Interp.Operators
import MojoSpec.Interp.Operand
import MojoSpec.Interp.Args
import MojoSpec.Interp.MadeCopies
import MojoSpec.Interp.Range
import MojoSpec.Interp.Thunk
import MojoSpec.Interp.Foreign
import MojoSpec.Interp.ForeignValues
import MojoSpec.Interp.ForeignMemory
import MojoSpec.Interp.ForeignLocks
import MojoSpec.Core.SystemCall
import MojoSpec.Core.OpenFlags
import MojoSpec.Interp.SystemCall
import MojoSpec.Interp.ForeignDescriptors
import MojoSpec.Interp.SystemTable
import MojoSpec.Core.ForeignNumbers
import MojoSpec.Core.ForeignState
import MojoSpec.Interp.ForeignResult
import MojoSpec.Parse.ForeignSource
import MojoSpec.Interp.ForeignHeap
import MojoSpec.Core.ForeignText
import MojoSpec.Interp.ForeignText
import MojoSpec.Interp.ForeignTextCalls
import MojoSpec.Interp.ForeignSort
import MojoSpec.Core.ForeignFormat
import MojoSpec.Interp.ForeignOutput
import MojoSpec.Core.SystemFiles
import MojoSpec.Interp.Environment
import MojoSpec.Interp.ForeignFiles
import MojoSpec.Core.ForeignMath
import MojoSpec.Interp.ForeignMath
import MojoSpec.Interp.Builtins
import MojoSpec.Interp.HashCalls
import MojoSpec.Interp.OwnHashers
import MojoSpec.Interp.NumberCalls
import MojoSpec.Interp.InputCalls
import MojoSpec.Interp.OutputText
import MojoSpec.Interp.VectorCalls
import MojoSpec.Interp.TableCalls
import MojoSpec.Interp.SystemCalls
import MojoSpec.Interp.Unwind
import MojoSpec.Interp.Written
import MojoSpec.Interp.String
import MojoSpec.Interp.TextViews
import MojoSpec.Interp.ListMethods
import MojoSpec.Interp.UnsetElements
import MojoSpec.Interp.Evaluators
import MojoSpec.Interp.ListMoves
import MojoSpec.Interp.Slices
import MojoSpec.Interp.View
import MojoSpec.Interp.ViewMethods
import MojoSpec.Interp.Window
import MojoSpec.Interp.AddressBook
import MojoSpec.Interp.PlacedValues
import MojoSpec.Interp.MissingValues
import MojoSpec.Interp.Address
import MojoSpec.Interp.PointerTarget
import MojoSpec.Interp.HeldComparison
import MojoSpec.Interp.Reserved
import MojoSpec.Interp.Memory
import MojoSpec.Interp.Pointer
import MojoSpec.Interp.RefIndices
import MojoSpec.Interp.Prepare
import MojoSpec.Interp.Assign
import MojoSpec.Interp.RegisterArgs
import MojoSpec.Interp.Release
import MojoSpec.Interp.Invert
import MojoSpec.Interp.Loop
import MojoSpec.Interp.StructCall
import MojoSpec.Interp.Eval
import MojoSpec.Interp.AtEnd
import MojoSpec.Interp.Run

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on execution. It imports and includes the section of each module
of its area, in reading order, so that a new section changes only this
chapter (#525).
-/

#doc (Manual) "Execution" =>

Execution runs a valid program, with its points of destruction made
explicit, step by step: what it prints, and how the run ends.

{includeReadable "." MojoGrimoire.Interp.Value "Values" MojoSpec.Interp.Value (level := 1)}

{includeReadable "." MojoGrimoire.Core.Philox "Random numbers" MojoSpec.Core.Philox (level := 1)}

{includeReadable "." MojoGrimoire.Core.SystemPlaces "Places in the file system" MojoSpec.Core.SystemPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Core.Pipes "What a pipe holds" MojoSpec.Core.Pipes (level := 1)}

{includeReadable "." MojoGrimoire.Core.System "What surrounds a run" MojoSpec.Core.System (level := 1)}

{includeReadable "." MojoGrimoire.Core.OpenFiles "Open files" MojoSpec.Core.OpenFiles (level := 1)}

{includeReadable "." MojoGrimoire.Core.ThreadOrder "The order of turns" MojoSpec.Core.ThreadOrder (level := 1)}

{includeReadable "." MojoGrimoire.Core.Directories "Removing files, and directories" MojoSpec.Core.Directories (level := 1)}

{includeReadable "." MojoGrimoire.Core.Links "Links, the working directory and temporary files" MojoSpec.Core.Links (level := 1)}

{includeReadable "." MojoGrimoire.Core.FileText "The texts of files and paths" MojoSpec.Core.FileText (level := 1)}

{includeReadable "." MojoGrimoire.Core.PathText "The text of a path" MojoSpec.Core.PathText (level := 1)}
{includeReadable "." MojoGrimoire.Interp.Pausing "Execution in parts" MojoSpec.Interp.Pausing (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Races "Data races" MojoSpec.Interp.Races (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ThreadNews "What a thread tells the others" MojoSpec.Interp.ThreadNews (level := 1)}

{includeReadable "." MojoGrimoire.Interp.InitReturns "The returns of an initializer" MojoSpec.Interp.InitReturns (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Machine "Runtime structure" MojoSpec.Interp.Machine (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Surroundings "Using the surroundings" MojoSpec.Interp.Surroundings (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Turn "Where a turn ends" MojoSpec.Interp.Turn (level := 1)}

{includeReadable "." MojoGrimoire.Core.Marks "Instructions on the run itself" MojoSpec.Core.Marks (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Marks "Marks and jumps" MojoSpec.Interp.Marks (level := 1)}

{includeReadable "." MojoGrimoire.Interp.FloatOperators "Operators on floating-point values" MojoSpec.Interp.FloatOperators (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Operators "Operators on values" MojoSpec.Interp.Operators (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Operand "Operands and arguments" MojoSpec.Interp.Operand (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Args "Arguments and helpers" MojoSpec.Interp.Args (level := 1)}

{includeReadable "." MojoGrimoire.Interp.MadeCopies "What a copy by keyword makes" MojoSpec.Interp.MadeCopies (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Range "Range values" MojoSpec.Interp.Range (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Thunk "Running a call of a value" MojoSpec.Interp.Thunk (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignValues "What crosses to C and back" MojoSpec.Interp.ForeignValues (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Foreign "What C functions do" MojoSpec.Interp.Foreign (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignMemory "C functions on memory" MojoSpec.Interp.ForeignMemory (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignLocks "Locks of C" MojoSpec.Interp.ForeignLocks (level := 1)}

{includeReadable "." MojoGrimoire.Core.SystemCall "Calls of the system" MojoSpec.Core.SystemCall (level := 1)}

{includeReadable "." MojoGrimoire.Core.OpenFlags "The flags of `open`" MojoSpec.Core.OpenFlags (level := 1)}

{includeReadable "." MojoGrimoire.Interp.SystemCall "What the system does" MojoSpec.Interp.SystemCall (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignDescriptors "C functions on file descriptors" MojoSpec.Interp.ForeignDescriptors (level := 1)}

{includeReadable "." MojoGrimoire.Interp.SystemTable "The calls of the system by their numbers" MojoSpec.Interp.SystemTable (level := 1)}

{includeReadable "." MojoGrimoire.Core.ForeignNumbers "Numbers that C functions compute" MojoSpec.Core.ForeignNumbers (level := 1)}

{includeReadable "." MojoGrimoire.Core.ForeignState "What the C library keeps" MojoSpec.Core.ForeignState (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignResult "Results and errors of C functions" MojoSpec.Interp.ForeignResult (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ForeignSource "Numbers of errors" MojoSpec.Parse.ForeignSource (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignHeap "Memory of C" MojoSpec.Interp.ForeignHeap (level := 1)}

{includeReadable "." MojoGrimoire.Core.ForeignText "What functions of C on texts compute" MojoSpec.Core.ForeignText (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignText "C functions on texts" MojoSpec.Interp.ForeignText (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignTextCalls "What texts for C do" MojoSpec.Interp.ForeignTextCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignSort "C functions that call back" MojoSpec.Interp.ForeignSort (level := 1)}

{includeReadable "." MojoGrimoire.Core.ForeignFormat "Formats of C" MojoSpec.Core.ForeignFormat (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignOutput "C functions that write" MojoSpec.Interp.ForeignOutput (level := 1)}

{includeReadable "." MojoGrimoire.Core.SystemFiles "Files and errors of the system" MojoSpec.Core.SystemFiles (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Environment "Variables in the memory of the program" MojoSpec.Interp.Environment (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignFiles "C functions on files and the system" MojoSpec.Interp.ForeignFiles (level := 1)}

{includeReadable "." MojoGrimoire.Core.ForeignMath "Exact functions of C on numbers" MojoSpec.Core.ForeignMath (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ForeignMath "C functions on floating-point numbers" MojoSpec.Interp.ForeignMath (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Builtins "The standard library's builtins" MojoSpec.Interp.Builtins (level := 1)}

{includeReadable "." MojoGrimoire.Interp.HashCalls "The hash operations" MojoSpec.Interp.HashCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.OwnHashers "Hashers of the program" MojoSpec.Interp.OwnHashers (level := 1)}

{includeReadable "." MojoGrimoire.Interp.NumberCalls "The functions of numbers" MojoSpec.Interp.NumberCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.InputCalls "Files, input and arguments" MojoSpec.Interp.InputCalls (level := 1)}
{includeReadable "." MojoGrimoire.Interp.OutputText "What goes to the outputs" MojoSpec.Interp.OutputText (level := 1)}

{includeReadable "." MojoGrimoire.Interp.VectorCalls "What the operations on vectors give" MojoSpec.Interp.VectorCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.TableCalls "The table operations" MojoSpec.Interp.TableCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.SystemCalls "The environment and the clock" MojoSpec.Interp.SystemCalls (level := 1)}
{includeReadable "." MojoGrimoire.Interp.String "String operations" MojoSpec.Interp.String (level := 1)}

{includeReadable "." MojoGrimoire.Interp.TextViews "Views of a text" MojoSpec.Interp.TextViews (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Unwind "Reading operands when a getter raises" MojoSpec.Interp.Unwind (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Written "The arguments of a write" MojoSpec.Interp.Written (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ListMoves "The moves inside a list" MojoSpec.Interp.ListMoves (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ListMethods "The methods of a list" MojoSpec.Interp.ListMethods (level := 1)}

{includeReadable "." MojoGrimoire.Interp.UnsetElements "Elements that hold no value" MojoSpec.Interp.UnsetElements (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Slices "Strided slices of a list" MojoSpec.Interp.Slices (level := 1)}

{includeReadable "." MojoGrimoire.Interp.View "Views" MojoSpec.Interp.View (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ViewMethods "What the methods of a view do" MojoSpec.Interp.ViewMethods (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Window "Bytes at another type" MojoSpec.Interp.Window (level := 1)}

{includeReadable "." MojoGrimoire.Interp.AddressBook "The address book" MojoSpec.Interp.AddressBook (level := 1)}

{includeReadable "." MojoGrimoire.Interp.PlacedValues "Values put into raw memory" MojoSpec.Interp.PlacedValues (level := 1)}

{includeReadable "." MojoGrimoire.Interp.MissingValues "Memory without a value" MojoSpec.Interp.MissingValues (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Address "From places to addresses and back" MojoSpec.Interp.Address (level := 1)}

{includeReadable "." MojoGrimoire.Interp.PointerTarget "What a pointer points to" MojoSpec.Interp.PointerTarget (level := 1)}

{includeReadable "." MojoGrimoire.Interp.HeldComparison "Comparisons of views and pointers in lists and arrays" MojoSpec.Interp.HeldComparison (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Reserved "Memory from the system" MojoSpec.Interp.Reserved (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Memory "Memory as bytes" MojoSpec.Interp.Memory (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Pointer "Pointers" MojoSpec.Interp.Pointer (level := 1)}

{includeReadable "." MojoGrimoire.Interp.RefIndices "Indices changed through their places" MojoSpec.Interp.RefIndices (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Prepare "Preparing arguments" MojoSpec.Interp.Prepare (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Assign "Assignment targets" MojoSpec.Interp.Assign (level := 1)}

{includeReadable "." MojoGrimoire.Interp.RegisterArgs "Arguments in registers" MojoSpec.Interp.RegisterArgs (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Release "Releases around expressions" MojoSpec.Interp.Release (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Invert "Inverting a struct's test" MojoSpec.Interp.Invert (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Loop "Loops" MojoSpec.Interp.Loop (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Evaluators "What evaluation passes on" MojoSpec.Interp.Evaluators (level := 1)}

{includeReadable "." MojoGrimoire.Interp.StructCall "Method calls and a struct's own copies and moves" MojoSpec.Interp.StructCall (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Eval "Evaluation" MojoSpec.Interp.Eval (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Threads "Several threads" MojoSpec.Interp.Threads (level := 1)}

{includeReadable "." MojoGrimoire.Interp.AtEnd "The end of a program" MojoSpec.Interp.AtEnd (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Run "Running a program" MojoSpec.Interp.Run (level := 1)}
