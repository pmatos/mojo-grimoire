import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Comptime.Norm
import MojoSpec.Comptime.Claims
import MojoSpec.Comptime.Scope
import MojoSpec.Comptime.Bind
import MojoSpec.Comptime.Members
import MojoSpec.Comptime.DefaultMethods
import MojoSpec.Comptime.Promises
import MojoSpec.Comptime.Names
import MojoSpec.Comptime.Evaluate
import MojoSpec.Comptime.VectorTypes
import MojoSpec.Comptime.Questions
import MojoSpec.Comptime.Arguments
import MojoSpec.Comptime.Expression
import MojoSpec.Comptime.Foreign
import MojoSpec.Comptime.TraitDefaults
import MojoSpec.Comptime.Calls
import MojoSpec.Comptime.Made
import MojoSpec.Comptime.StructValues
import MojoSpec.Comptime.Meaning
import MojoSpec.Comptime.TraitParts
import MojoSpec.Comptime.PrintedName
import MojoSpec.Comptime.Conditions
import MojoSpec.Comptime.LiteralType
import MojoSpec.Comptime.TypeOf
import MojoSpec.Comptime.Reflection
import MojoSpec.Comptime.OpenInits
import MojoSpec.Comptime.Request
import MojoSpec.Comptime.Reached
import MojoSpec.Comptime.Grant
import MojoSpec.Comptime.Decided
import MojoSpec.Comptime.Statement
import MojoSpec.Comptime.Declared
import MojoSpec.Comptime.Symbolic
import MojoSpec.Comptime.Program
import MojoSpec.Comptime.Expand
import MojoSpec.Comptime.Conformance
import MojoSpec.Comptime.Requirements
import MojoSpec.Parse.BuildSource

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

{includeReadable "." MojoGrimoire.Comptime.Members "The members that a trait asks for" MojoSpec.Comptime.Members (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.DefaultMethods "Default methods" MojoSpec.Comptime.DefaultMethods (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Promises "What the bounds of a type parameter promise" MojoSpec.Comptime.Promises (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Names "Looking a name up" MojoSpec.Comptime.Names (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Evaluate "Computing a value at compile time" MojoSpec.Comptime.Evaluate (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.VectorTypes "Vectors whose lanes are counted at compile time" MojoSpec.Comptime.VectorTypes (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Arguments "Finding the values of parameters" MojoSpec.Comptime.Arguments (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Questions "Questions about types" MojoSpec.Comptime.Questions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Foreign "Naming a C function" MojoSpec.Comptime.Foreign (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Expression "Expressions that name compile-time code" MojoSpec.Comptime.Expression (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TraitDefaults "Default values that a trait declares" MojoSpec.Comptime.TraitDefaults (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Calls "Calls and other expressions of compile time" MojoSpec.Comptime.Calls (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Made "When a call makes its constants" MojoSpec.Comptime.Made (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.StructValues "Values of structs" MojoSpec.Comptime.StructValues (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Meaning "What an expression means at compile time" MojoSpec.Comptime.Meaning (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TraitParts "Traits of types that hold values" MojoSpec.Comptime.TraitParts (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.PrintedName "The name that a struct with parameters writes" MojoSpec.Comptime.PrintedName (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Conditions "Traits and methods with a condition" MojoSpec.Comptime.Conditions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LiteralType "Types with one value" MojoSpec.Comptime.LiteralType (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TypeOf "The type of an expression" MojoSpec.Comptime.TypeOf (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenInits "Initializers with parameters of their own" MojoSpec.Comptime.OpenInits (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Reflection "The members of `reflect[T]`" MojoSpec.Comptime.Reflection (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Request "Which declarations a program reaches" MojoSpec.Comptime.Request (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Reached "The bodies that a run reaches" MojoSpec.Comptime.Reached (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Grant "What a claim gives a type" MojoSpec.Comptime.Grant (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Decided "Conditions known in every instance" MojoSpec.Comptime.Decided (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Statement "What compile-time statements run" MojoSpec.Comptime.Statement (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Declared "Statements checked for all values" MojoSpec.Comptime.Declared (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Conformance "What a struct owes its traits" MojoSpec.Comptime.Conformance (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Requirements "What a struct gives its traits" MojoSpec.Comptime.Requirements (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Symbolic "Checking every declaration" MojoSpec.Comptime.Symbolic (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Program "The program that runs" MojoSpec.Comptime.Program (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Expand "The whole pass" MojoSpec.Comptime.Expand (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BuildSource "Questions about the build" MojoSpec.Parse.BuildSource (level := 1)}
