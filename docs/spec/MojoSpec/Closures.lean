import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Comptime.Captures
import MojoSpec.Comptime.CaptureList
import MojoSpec.Comptime.Taken
import MojoSpec.Comptime.ResultOrigins
import MojoSpec.Comptime.Closures
import MojoSpec.Comptime.ClosureNumbers
import MojoSpec.Comptime.NestedDecorators
import MojoSpec.Comptime.Lambdas
import MojoSpec.Comptime.LambdaTypes
import MojoSpec.Comptime.LambdaOrder
import MojoSpec.Comptime.LambdaArguments
import MojoSpec.Comptime.Hidden
import MojoSpec.Comptime.ValueCalls
import MojoSpec.Comptime.OpenClosures
import MojoSpec.Comptime.FunctionTraits
import MojoSpec.Comptime.HeldFunctions
import MojoSpec.Comptime.FunctionTypes
import MojoSpec.Parse.FunctionTypes
import MojoSpec.Parse.BracketParams
import MojoSpec.Comptime.OpenTypes
import MojoSpec.Comptime.OpenedHeads
import MojoSpec.Comptime.OpenForms
import MojoSpec.Comptime.OpenFunctions
import MojoSpec.Comptime.OpenValues
import MojoSpec.Comptime.OpenChecks
import MojoSpec.Comptime.ClosureConversions

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on functions inside functions. It imports and includes the section of each
module of its area, in reading order, so that a new section changes only this
chapter (#525).
-/

#doc (Manual) "Closures" =>

A function may be declared inside another one and use the variables around it. It is then
a closure, a value that holds what it captures. This chapter says what a closure is, what it
captures and how long that lives, how a function without a name is written, and what function
types ask as traits. A closure is replaced by a function or a struct of the program, and the
later chapters say what those do.

{includeReadable "." MojoGrimoire.Comptime.Captures "The variables that a body uses" MojoSpec.Comptime.Captures (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.CaptureList "Capture lists" MojoSpec.Comptime.CaptureList (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Taken "What a closure refers to" MojoSpec.Comptime.Taken (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ResultOrigins "References as results of closures" MojoSpec.Comptime.ResultOrigins (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Closures "Functions inside functions" MojoSpec.Comptime.Closures (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ClosureNumbers "Closures that are one in every instance" MojoSpec.Comptime.ClosureNumbers (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.NestedDecorators "Decorators of a function inside another" MojoSpec.Comptime.NestedDecorators (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Lambdas "Functions without a name" MojoSpec.Comptime.Lambdas (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LambdaTypes "The types of a function without a name" MojoSpec.Comptime.LambdaTypes (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LambdaOrder "What a call tells before a function without a name" MojoSpec.Comptime.LambdaOrder (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LambdaArguments "Functions without a name as arguments" MojoSpec.Comptime.LambdaArguments (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Hidden "What a call passes for a closure" MojoSpec.Comptime.Hidden (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ValueCalls "Calls of values" MojoSpec.Comptime.ValueCalls (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenClosures "Closures with parameters in brackets" MojoSpec.Comptime.OpenClosures (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.FunctionTraits "Function types as traits" MojoSpec.Comptime.FunctionTraits (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.HeldFunctions "Functions given for a function type as a trait" MojoSpec.Comptime.HeldFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.FunctionTypes "Function types at compile time" MojoSpec.Comptime.FunctionTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FunctionTypes "The parts of a function type" MojoSpec.Parse.FunctionTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BracketParams "The syntax of parameters in brackets" MojoSpec.Parse.BracketParams (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenTypes "Function types with parameters in brackets" MojoSpec.Comptime.OpenTypes (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenedHeads "Open types in functions inside functions" MojoSpec.Comptime.OpenedHeads (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenForms "Function types with open arguments" MojoSpec.Comptime.OpenForms (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenFunctions "Which functions fit a function type with brackets" MojoSpec.Comptime.OpenFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenValues "Functions with brackets as values" MojoSpec.Comptime.OpenValues (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenChecks "The errors of a function type with brackets" MojoSpec.Comptime.OpenChecks (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ClosureConversions "Conversions of closures by initializers with brackets" MojoSpec.Comptime.ClosureConversions (level := 1)}
