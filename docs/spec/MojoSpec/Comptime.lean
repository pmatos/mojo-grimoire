import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.ComptimeLine
import MojoSpec.Comptime.Norm
import MojoSpec.Comptime.Claims
import MojoSpec.Comptime.Scope
import MojoSpec.Comptime.Bind
import MojoSpec.Comptime.Origins
import MojoSpec.Comptime.Members
import MojoSpec.Comptime.DefaultMethods
import MojoSpec.Comptime.Promises
import MojoSpec.Comptime.CopiedPlaces
import MojoSpec.Comptime.KnownMembers
import MojoSpec.Comptime.HeldMembers
import MojoSpec.Comptime.MemberValues
import MojoSpec.Comptime.Turns
import MojoSpec.Comptime.Names
import MojoSpec.Comptime.Opened
import MojoSpec.Comptime.BuiltValues
import MojoSpec.Comptime.Evaluate
import MojoSpec.Comptime.LibraryConstants
import MojoSpec.Comptime.VectorTypes
import MojoSpec.Core.StaticTuple
import MojoSpec.Comptime.Questions
import MojoSpec.Comptime.Match
import MojoSpec.Comptime.TypeArguments
import MojoSpec.Comptime.AppliedLibrary
import MojoSpec.Comptime.StructNeeds
import MojoSpec.Comptime.Arguments
import MojoSpec.Comptime.Inferred
import MojoSpec.Comptime.Called
import MojoSpec.Comptime.AddedInits
import MojoSpec.Comptime.Apply
import MojoSpec.Comptime.MethodConstants
import MojoSpec.Comptime.Reach
import MojoSpec.Comptime.Choice
import MojoSpec.Comptime.PackUses
import MojoSpec.Comptime.Packs
import MojoSpec.Comptime.PackTargets
import MojoSpec.Comptime.RefusedCalls
import MojoSpec.Comptime.Construct
import MojoSpec.Comptime.Conversions
import MojoSpec.Comptime.MadeStructs
import MojoSpec.Comptime.OpenCalls
import MojoSpec.Comptime.OpenGetters
import MojoSpec.Comptime.ParameterParts
import MojoSpec.Comptime.Updates
import MojoSpec.Comptime.OwnIndex
import MojoSpec.Comptime.Hashers
import MojoSpec.Comptime.ImplicitConstants
import MojoSpec.Comptime.Expression
import MojoSpec.Comptime.Places
import MojoSpec.Comptime.Foreign
import MojoSpec.Comptime.TraitDefaults
import MojoSpec.Comptime.Operators
import MojoSpec.Comptime.CasePatterns
import MojoSpec.Comptime.Clauses
import MojoSpec.Comptime.ByteOrder
import MojoSpec.Comptime.Calls
import MojoSpec.Comptime.SystemCall
import MojoSpec.Comptime.Made
import MojoSpec.Comptime.Meaning
import MojoSpec.Comptime.UnknownValues
import MojoSpec.Comptime.TraitParts
import MojoSpec.Comptime.PrintedName
import MojoSpec.Comptime.Levels
import MojoSpec.Comptime.Conditions
import MojoSpec.Comptime.LiteralType
import MojoSpec.Comptime.LiteralParams
import MojoSpec.Comptime.TypeExpressions
import MojoSpec.Comptime.LocalConstants
import MojoSpec.Comptime.TypeOf
import MojoSpec.Comptime.Reflection
import MojoSpec.Comptime.Rebind
import MojoSpec.Comptime.DefaultValues
import MojoSpec.Comptime.Request
import MojoSpec.Comptime.ExpectedConstants
import MojoSpec.Comptime.Matching
import MojoSpec.Comptime.PatternValues
import MojoSpec.Comptime.TypeComparison
import MojoSpec.Comptime.Grant
import MojoSpec.Comptime.Decided
import MojoSpec.Comptime.ExpectedMembers
import MojoSpec.Comptime.OpenVariables
import MojoSpec.Comptime.PartsRead
import MojoSpec.Comptime.ErrorExit
import MojoSpec.Comptime.Arms
import MojoSpec.Comptime.Statement
import MojoSpec.Comptime.Rounds
import MojoSpec.Comptime.Parameters
import MojoSpec.Comptime.Declared
import MojoSpec.Comptime.RepeatedNames
import MojoSpec.Comptime.Declaration
import MojoSpec.Comptime.Symbolic
import MojoSpec.Comptime.Expand
import MojoSpec.Comptime.Program
import MojoSpec.Comptime.Conformance
import MojoSpec.Comptime.Requirements
import MojoSpec.Comptime.FunctionNames
import MojoSpec.Parse.BuildSource
import MojoSpec.Comptime.Globals
import MojoSpec.Comptime.ValueBrackets
import MojoSpec.Comptime.OrderingValues
import MojoSpec.Parse.CallPlaces
import MojoSpec.Parse.Places
import MojoSpec.Parse.AssertPlaces
import MojoSpec.Parse.SmallCalls
import MojoSpec.Parse.NumericSource
import MojoSpec.Parse.SmallSource
import MojoSpec.Parse.LoggerSource
import MojoSpec.Parse.RandomSource
import MojoSpec.Parse.IntrinsicSource
import MojoSpec.Comptime.Instructions
import MojoSpec.Parse.DTypeSource
import MojoSpec.Parse.LengthSource
import MojoSpec.Core.DType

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

A function inside a function is replaced in the same way, by a function or a
struct of the program, as the next chapter says.

{includeReadable "." MojoGrimoire.Parse.ComptimeLine "Programs with compile-time code" MojoSpec.Parse.ComptimeLine (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Norm "When two values are the same" MojoSpec.Comptime.Norm (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Claims "What proves a claim" MojoSpec.Comptime.Claims (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Scope "What a name of compile time stands for" MojoSpec.Comptime.Scope (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Bind "Arguments in brackets and their parameters" MojoSpec.Comptime.Bind (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Origins "Types that name places" MojoSpec.Comptime.Origins (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Members "The members that a trait asks for" MojoSpec.Comptime.Members (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.DefaultMethods "Default methods" MojoSpec.Comptime.DefaultMethods (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Promises "What the bounds of a type parameter promise" MojoSpec.Comptime.Promises (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.CopiedPlaces "Copies in generic code" MojoSpec.Comptime.CopiedPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.KnownMembers "Members that a trait fixes" MojoSpec.Comptime.KnownMembers (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.HeldMembers "Lists of members that a trait fixes" MojoSpec.Comptime.HeldMembers (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.MemberValues "Members where the struct is known" MojoSpec.Comptime.MemberValues (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Turns "Checks of compile-time code and their turns" MojoSpec.Comptime.Turns (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Names "Looking a name up" MojoSpec.Comptime.Names (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Opened "Types that leave parameters open" MojoSpec.Comptime.Opened (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.BuiltValues "Constants that a call of their type gives" MojoSpec.Comptime.BuiltValues (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Evaluate "Computing a value at compile time" MojoSpec.Comptime.Evaluate (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LibraryConstants "Constants of library types" MojoSpec.Comptime.LibraryConstants (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.VectorTypes "Vectors whose lanes are counted at compile time" MojoSpec.Comptime.VectorTypes (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Match "What the type of an argument tells" MojoSpec.Comptime.Match (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TypeArguments "Types as arguments" MojoSpec.Comptime.TypeArguments (level := 1)}

{includeReadable "." MojoGrimoire.Core.StaticTuple "The types of static tuples" MojoSpec.Core.StaticTuple (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.StructNeeds "A struct in its own parameters" MojoSpec.Comptime.StructNeeds (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Arguments "Finding the values of parameters" MojoSpec.Comptime.Arguments (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Inferred "What arguments tell of parameters" MojoSpec.Comptime.Inferred (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Questions "Questions about types" MojoSpec.Comptime.Questions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Foreign "Naming a C function" MojoSpec.Comptime.Foreign (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Apply "A declaration with arguments in brackets" MojoSpec.Comptime.Apply (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.MethodConstants "A method as a constant" MojoSpec.Comptime.MethodConstants (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Called "Calls of a value with parameters in brackets" MojoSpec.Comptime.Called (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.SystemCall "Calling the system by an instruction" MojoSpec.Comptime.SystemCall (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.MadeStructs "Values of structs from compile time" MojoSpec.Comptime.MadeStructs (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenGetters "Subscripts and attributes with parameters in brackets" MojoSpec.Comptime.OpenGetters (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ParameterParts "Subscripts whose index is a parameter in brackets" MojoSpec.Comptime.ParameterParts (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Updates "Augmented assignments with parameters in brackets" MojoSpec.Comptime.Updates (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OwnIndex "Values that stand for an index with parameters in brackets" MojoSpec.Comptime.OwnIndex (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Hashers "Hashers of the program for each type of number" MojoSpec.Comptime.Hashers (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ImplicitConstants "Constants that a use copies" MojoSpec.Comptime.ImplicitConstants (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Expression "Expressions that name compile-time code" MojoSpec.Comptime.Expression (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Places "Places in compile-time code" MojoSpec.Comptime.Places (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TraitDefaults "Default values that a trait declares" MojoSpec.Comptime.TraitDefaults (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.PackUses "Uses of arguments of several types" MojoSpec.Comptime.PackUses (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Packs "Arguments of several types" MojoSpec.Comptime.Packs (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.PackTargets "What takes the arguments of several types" MojoSpec.Comptime.PackTargets (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.RefusedCalls "Calls that nothing takes" MojoSpec.Comptime.RefusedCalls (level := 1)}
{includeReadable "." MojoGrimoire.Comptime.OpenCalls "Calls of open declarations" MojoSpec.Comptime.OpenCalls (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Choice "Which of several declarations a call runs" MojoSpec.Comptime.Choice (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Reach "What a run at compile time may reach" MojoSpec.Comptime.Reach (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.AddedInits "The initializers of an instance" MojoSpec.Comptime.AddedInits (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Construct "Constructing a value of a struct" MojoSpec.Comptime.Construct (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Conversions "Initializers for conversions" MojoSpec.Comptime.Conversions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Operators "Operators with parameters in brackets" MojoSpec.Comptime.Operators (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.CasePatterns "Patterns for the cases of a type with parameters" MojoSpec.Comptime.CasePatterns (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Clauses "The clauses of a comprehension" MojoSpec.Comptime.Clauses (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Calls "Calls and other expressions of compile time" MojoSpec.Comptime.Calls (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ByteOrder "The order of bytes" MojoSpec.Comptime.ByteOrder (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Made "When a call makes its constants" MojoSpec.Comptime.Made (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.AppliedLibrary "Library types with their arguments" MojoSpec.Comptime.AppliedLibrary (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Meaning "What an expression means at compile time" MojoSpec.Comptime.Meaning (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.UnknownValues "Values that are not known" MojoSpec.Comptime.UnknownValues (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TraitParts "Traits of types that hold values" MojoSpec.Comptime.TraitParts (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.PrintedName "The name that a struct with parameters writes" MojoSpec.Comptime.PrintedName (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Levels "Levels of inlining" MojoSpec.Comptime.Levels (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.DefaultValues "The value of a default" MojoSpec.Comptime.DefaultValues (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Conditions "Traits and methods with a condition" MojoSpec.Comptime.Conditions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LiteralType "Types with one value" MojoSpec.Comptime.LiteralType (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LiteralParams "Parameters that are literals" MojoSpec.Comptime.LiteralParams (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TypeOf "The type of an expression" MojoSpec.Comptime.TypeOf (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TypeExpressions "Types that an expression picks" MojoSpec.Comptime.TypeExpressions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Reflection "The members of `reflect[T]`" MojoSpec.Comptime.Reflection (level := 1)}
{includeReadable "." MojoGrimoire.Comptime.FunctionNames "The names of functions" MojoSpec.Comptime.FunctionNames (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Rebind "Rebinding a value of compile time" MojoSpec.Comptime.Rebind (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Request "Which declarations a program reaches" MojoSpec.Comptime.Request (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ExpectedConstants "Members that an expected type may name" MojoSpec.Comptime.ExpectedConstants (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Matching "Patterns of compile-time code" MojoSpec.Comptime.Matching (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.PatternValues "What a pattern asks of a constant" MojoSpec.Comptime.PatternValues (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TypeComparison "Types as values that are compared" MojoSpec.Comptime.TypeComparison (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Grant "What a claim gives a type" MojoSpec.Comptime.Grant (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Decided "Conditions known in every instance" MojoSpec.Comptime.Decided (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ExpectedMembers "Members of the expected type" MojoSpec.Comptime.ExpectedMembers (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OpenVariables "Variables whose first value completes their type" MojoSpec.Comptime.OpenVariables (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.PartsRead "Fields that a branch reads and sets" MojoSpec.Comptime.PartsRead (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ErrorExit "The generic exit of a with statement" MojoSpec.Comptime.ErrorExit (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LocalConstants "Constants of a block" MojoSpec.Comptime.LocalConstants (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Arms "The branch that a condition chooses" MojoSpec.Comptime.Arms (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Statement "What compile-time statements run" MojoSpec.Comptime.Statement (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Rounds "The rounds of a loop of compile time" MojoSpec.Comptime.Rounds (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Parameters "Parameters checked for all values" MojoSpec.Comptime.Parameters (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Declared "Statements checked for all values" MojoSpec.Comptime.Declared (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.RepeatedNames "Members of one name" MojoSpec.Comptime.RepeatedNames (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Conformance "What a struct owes its traits" MojoSpec.Comptime.Conformance (level := 1)}
{includeReadable "." MojoGrimoire.Comptime.Declaration "The constants of a declaration" MojoSpec.Comptime.Declaration (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Requirements "What a struct gives its traits" MojoSpec.Comptime.Requirements (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Symbolic "Checking every declaration" MojoSpec.Comptime.Symbolic (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Expand "The program without compile-time code" MojoSpec.Comptime.Expand (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Program "The program that runs" MojoSpec.Comptime.Program (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BuildSource "Questions about the build" MojoSpec.Parse.BuildSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SmallSource "Small functions of the library" MojoSpec.Parse.SmallSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NumericSource "Limits and parts of numbers" MojoSpec.Parse.NumericSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LoggerSource "The logger" MojoSpec.Parse.LoggerSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.RandomSource "Random numbers of the library" MojoSpec.Parse.RandomSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SmallCalls "Calls that stand for an expression" MojoSpec.Parse.SmallCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Places "The place of a call" MojoSpec.Parse.Places (level := 1)}
{includeReadable "." MojoGrimoire.Parse.CallPlaces "The place of the caller" MojoSpec.Parse.CallPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Parse.AssertPlaces "The places of asserts" MojoSpec.Parse.AssertPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Globals "Constants that are places" MojoSpec.Comptime.Globals (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ValueBrackets "Values in the brackets of library functions" MojoSpec.Comptime.ValueBrackets (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.OrderingValues "Orderings that are computed" MojoSpec.Comptime.OrderingValues (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Instructions "Bodies that depend on types" MojoSpec.Comptime.Instructions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IntrinsicSource "What an instruction gives" MojoSpec.Parse.IntrinsicSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DTypeSource "The type DType" MojoSpec.Parse.DTypeSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LengthSource "The type SIMDLength" MojoSpec.Parse.LengthSource (level := 1)}

{includeReadable "." MojoGrimoire.Core.DType "The number behind a DType" MojoSpec.Core.DType (level := 1)}
