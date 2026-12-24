import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Comptime.Norm
import MojoSpec.Comptime.Claims
import MojoSpec.Comptime.Scope
import MojoSpec.Comptime.Bind
import MojoSpec.Comptime.Names
import MojoSpec.Comptime.Evaluate
import MojoSpec.Comptime.Arguments
import MojoSpec.Comptime.Expression
import MojoSpec.Comptime.Foreign
import MojoSpec.Comptime.TraitDefaults
import MojoSpec.Comptime.Calls
import MojoSpec.Comptime.Made
import MojoSpec.Comptime.Meaning
import MojoSpec.Comptime.PrintedName
import MojoSpec.Comptime.Levels
import MojoSpec.Comptime.Request
import MojoSpec.Comptime.Decided
import MojoSpec.Comptime.Statement
import MojoSpec.Comptime.Declared
import MojoSpec.Comptime.Symbolic
import MojoSpec.Comptime.Program
import MojoSpec.Parse.BuildSource
import MojoSpec.Comptime.Globals
import MojoSpec.Parse.Places
import MojoSpec.Parse.SmallCalls
import MojoSpec.Parse.SmallSource
import MojoSpec.Parse.LoggerSource
import MojoSpec.Parse.RandomSource

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on compile-time code. It imports and includes the section of each
module of its area, in reading order, so that a new section changes only this
chapter (#525).
-/

#doc (Manual) "Compile-time code" =>

Part of a Mojo program runs before the program does. `comptime N = e` computes
a constant, `def f[n: Int]()` declares a function for each value of `n`,
`struct Box[T: Copyable]` a struct for each type `T`, and `comptime if`,
`comptime for` and `comptime assert` choose, repeat and check code by such
values.

One idea explains all of it. Compile-time code does what the same code would do
in the running program, and its results become values of the program. A function
or a struct with parameters is an ordinary one for each set of their values.
This chapter says so in two steps. Every declaration is checked once, for all
values of its parameters. Then the program is expanded: each construct of
compile time is replaced by the ordinary code that it stands for, and the later
chapters say what that does.

{includeReadable "." MojoGrimoire.Comptime.Norm "When two values are the same" MojoSpec.Comptime.Norm (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Claims "What proves a claim" MojoSpec.Comptime.Claims (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Scope "What a name of compile time stands for" MojoSpec.Comptime.Scope (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Bind "Arguments in brackets and their parameters" MojoSpec.Comptime.Bind (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Names "Looking a name up" MojoSpec.Comptime.Names (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Evaluate "Computing a value at compile time" MojoSpec.Comptime.Evaluate (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Arguments "Finding the values of parameters" MojoSpec.Comptime.Arguments (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Foreign "Naming a C function" MojoSpec.Comptime.Foreign (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Expression "Expressions that name compile-time code" MojoSpec.Comptime.Expression (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TraitDefaults "Default values that a trait declares" MojoSpec.Comptime.TraitDefaults (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Calls "Calls and other expressions of compile time" MojoSpec.Comptime.Calls (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Made "When a call makes its constants" MojoSpec.Comptime.Made (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Meaning "What an expression means at compile time" MojoSpec.Comptime.Meaning (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.PrintedName "The name that a struct with parameters writes" MojoSpec.Comptime.PrintedName (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Levels "Levels of inlining" MojoSpec.Comptime.Levels (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Request "Which declarations a program reaches" MojoSpec.Comptime.Request (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Decided "Conditions known in every instance" MojoSpec.Comptime.Decided (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Statement "What compile-time statements run" MojoSpec.Comptime.Statement (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Declared "Statements checked for all values" MojoSpec.Comptime.Declared (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Symbolic "Checking every declaration" MojoSpec.Comptime.Symbolic (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Program "The program that runs" MojoSpec.Comptime.Program (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BuildSource "Questions about the build" MojoSpec.Parse.BuildSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SmallSource "Small functions of the library" MojoSpec.Parse.SmallSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LoggerSource "The logger" MojoSpec.Parse.LoggerSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.RandomSource "Random numbers of the library" MojoSpec.Parse.RandomSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SmallCalls "Calls that stand for an expression" MojoSpec.Parse.SmallCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Places "The place of a call" MojoSpec.Parse.Places (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Globals "Constants that are places" MojoSpec.Comptime.Globals (level := 1)}
