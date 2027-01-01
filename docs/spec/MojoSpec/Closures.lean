import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Comptime.Captures
import MojoSpec.Comptime.CaptureList
import MojoSpec.Comptime.Taken
import MojoSpec.Comptime.ResultOrigins
import MojoSpec.Comptime.Closures
import MojoSpec.Comptime.NestedDecorators
import MojoSpec.Comptime.Lambdas
import MojoSpec.Comptime.LambdaTypes
import MojoSpec.Comptime.Hidden
import MojoSpec.Comptime.ValueCalls
import MojoSpec.Comptime.FunctionTraits
import MojoSpec.Comptime.HeldFunctions
import MojoSpec.Comptime.FunctionTypes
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

{includeReadable "." MojoGrimoire.Comptime.NestedDecorators "Decorators of a function inside another" MojoSpec.Comptime.NestedDecorators (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Lambdas "Functions without a name" MojoSpec.Comptime.Lambdas (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LambdaTypes "Functions without a name as arguments" MojoSpec.Comptime.LambdaTypes (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Hidden "What a call passes for a closure" MojoSpec.Comptime.Hidden (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ValueCalls "Calls of values" MojoSpec.Comptime.ValueCalls (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.FunctionTraits "Function types as traits" MojoSpec.Comptime.FunctionTraits (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.HeldFunctions "Functions given for a function type as a trait" MojoSpec.Comptime.HeldFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.FunctionTypes "Function types at compile time" MojoSpec.Comptime.FunctionTypes (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ClosureConversions "Conversions of closures by initializers with brackets" MojoSpec.Comptime.ClosureConversions (level := 1)}
