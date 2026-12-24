import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Core.Philox
import MojoSpec.Core.System
import MojoSpec.Core.Directories
import MojoSpec.Core.Links
import MojoSpec.Core.FileText
import MojoSpec.Core.PathText
import MojoSpec.Interp.Value
import MojoSpec.Interp.Machine
import MojoSpec.Interp.FloatOperators
import MojoSpec.Interp.Operators
import MojoSpec.Interp.Operand
import MojoSpec.Interp.Args
import MojoSpec.Interp.Range
import MojoSpec.Interp.Thunk
import MojoSpec.Interp.Foreign
import MojoSpec.Interp.Builtins
import MojoSpec.Interp.HashCalls
import MojoSpec.Interp.NumberCalls
import MojoSpec.Interp.InputCalls
import MojoSpec.Interp.VectorCalls
import MojoSpec.Interp.TableCalls
import MojoSpec.Interp.SystemCalls
import MojoSpec.Interp.Unwind
import MojoSpec.Interp.String
import MojoSpec.Interp.TextViews
import MojoSpec.Interp.ListMethods
import MojoSpec.Interp.ListMoves
import MojoSpec.Interp.Slices
import MojoSpec.Interp.View
import MojoSpec.Interp.ViewMethods
import MojoSpec.Interp.Window
import MojoSpec.Interp.AddressBook
import MojoSpec.Interp.Address
import MojoSpec.Interp.PointerTarget
import MojoSpec.Interp.Reserved
import MojoSpec.Interp.Memory
import MojoSpec.Interp.Pointer
import MojoSpec.Interp.RefIndices
import MojoSpec.Interp.Prepare
import MojoSpec.Interp.Assign
import MojoSpec.Interp.Release
import MojoSpec.Interp.Invert
import MojoSpec.Interp.Loop
import MojoSpec.Interp.StructCall
import MojoSpec.Interp.Eval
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

{includeReadable "." MojoGrimoire.Core.System "What surrounds a run" MojoSpec.Core.System (level := 1)}

{includeReadable "." MojoGrimoire.Core.Directories "Removing files, and directories" MojoSpec.Core.Directories (level := 1)}

{includeReadable "." MojoGrimoire.Core.Links "Links, the working directory and temporary files" MojoSpec.Core.Links (level := 1)}

{includeReadable "." MojoGrimoire.Core.FileText "The texts of files and paths" MojoSpec.Core.FileText (level := 1)}

{includeReadable "." MojoGrimoire.Core.PathText "The text of a path" MojoSpec.Core.PathText (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Machine "Runtime structure" MojoSpec.Interp.Machine (level := 1)}

{includeReadable "." MojoGrimoire.Interp.FloatOperators "Operators on floating-point values" MojoSpec.Interp.FloatOperators (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Operators "Operators on values" MojoSpec.Interp.Operators (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Operand "Operands and arguments" MojoSpec.Interp.Operand (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Args "Arguments and helpers" MojoSpec.Interp.Args (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Range "Range values" MojoSpec.Interp.Range (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Thunk "Running a call of a value" MojoSpec.Interp.Thunk (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Foreign "What C functions do" MojoSpec.Interp.Foreign (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Builtins "The standard library's builtins" MojoSpec.Interp.Builtins (level := 1)}

{includeReadable "." MojoGrimoire.Interp.HashCalls "The hash operations" MojoSpec.Interp.HashCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.NumberCalls "The functions of numbers" MojoSpec.Interp.NumberCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.InputCalls "Files, input and arguments" MojoSpec.Interp.InputCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.VectorCalls "What the operations on vectors give" MojoSpec.Interp.VectorCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.TableCalls "The table operations" MojoSpec.Interp.TableCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.SystemCalls "The environment and the clock" MojoSpec.Interp.SystemCalls (level := 1)}
{includeReadable "." MojoGrimoire.Interp.String "String operations" MojoSpec.Interp.String (level := 1)}

{includeReadable "." MojoGrimoire.Interp.TextViews "Views of a text" MojoSpec.Interp.TextViews (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Unwind "Reading operands when a getter raises" MojoSpec.Interp.Unwind (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ListMoves "The moves inside a list" MojoSpec.Interp.ListMoves (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ListMethods "The methods of a list" MojoSpec.Interp.ListMethods (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Slices "Strided slices of a list" MojoSpec.Interp.Slices (level := 1)}

{includeReadable "." MojoGrimoire.Interp.View "Views" MojoSpec.Interp.View (level := 1)}

{includeReadable "." MojoGrimoire.Interp.ViewMethods "What the methods of a view do" MojoSpec.Interp.ViewMethods (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Window "Bytes at another type" MojoSpec.Interp.Window (level := 1)}

{includeReadable "." MojoGrimoire.Interp.AddressBook "The address book" MojoSpec.Interp.AddressBook (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Address "From places to addresses and back" MojoSpec.Interp.Address (level := 1)}

{includeReadable "." MojoGrimoire.Interp.PointerTarget "What a pointer points to" MojoSpec.Interp.PointerTarget (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Reserved "Memory from the system" MojoSpec.Interp.Reserved (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Memory "Memory as bytes" MojoSpec.Interp.Memory (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Pointer "Pointers" MojoSpec.Interp.Pointer (level := 1)}

{includeReadable "." MojoGrimoire.Interp.RefIndices "Indices changed through their places" MojoSpec.Interp.RefIndices (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Prepare "Preparing arguments" MojoSpec.Interp.Prepare (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Assign "Assignment targets" MojoSpec.Interp.Assign (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Release "Releases around expressions" MojoSpec.Interp.Release (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Invert "Inverting a struct's test" MojoSpec.Interp.Invert (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Loop "Loops" MojoSpec.Interp.Loop (level := 1)}

{includeReadable "." MojoGrimoire.Interp.StructCall "Method calls and a struct's own copies and moves" MojoSpec.Interp.StructCall (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Eval "Evaluation" MojoSpec.Interp.Eval (level := 1)}

{includeReadable "." MojoGrimoire.Interp.Run "Running a program" MojoSpec.Interp.Run (level := 1)}
