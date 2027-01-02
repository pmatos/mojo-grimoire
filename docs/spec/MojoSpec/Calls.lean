import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.Declares
import MojoSpec.Parse.DefaultValues
import MojoSpec.Check.Binding
import MojoSpec.Parse.GenericArgs
import MojoSpec.Parse.BoundCalls
import MojoSpec.Core.StaticMethods
import MojoSpec.Parse.Callees
import MojoSpec.Parse.CallShapes
import MojoSpec.Parse.InstanceRounds
import MojoSpec.Parse.KeywordPacks
import MojoSpec.Parse.Keywords
import MojoSpec.Parse.PackBody
import MojoSpec.Parse.PackSyntax
import MojoSpec.Parse.PackedTuple
import MojoSpec.Parse.Packs
import MojoSpec.Comptime.PackValues
import MojoSpec.Parse.StoredFirst
import MojoSpec.Parse.ChainPlaces
import MojoSpec.Parse.StoreTargets
import MojoSpec.Parse.Subscripts
import MojoSpec.Core.ReferenceResult
import MojoSpec.Parse.FunctionConversions
import MojoSpec.Parse.MathTraits
import MojoSpec.Parse.ManyUpdates
import MojoSpec.Parse.IndexNames
import MojoSpec.Parse.IndexerSource
import MojoSpec.Parse.VariadicValues
import MojoSpec.Parse.OriginFunctions
import MojoSpec.Parse.CalledOverloads
import MojoSpec.Comptime.EqualForOneType
import MojoSpec.Parse.OverloadedValues
import MojoSpec.Parse.TurnedValues
import MojoSpec.Parse.LibraryValues
import MojoSpec.Parse.BindCalls
import MojoSpec.Parse.MethodBrackets
import MojoSpec.Parse.Initializers
import MojoSpec.Parse.DefaultInits
import MojoSpec.Parse.OpenConversions
import MojoSpec.Parse.LateConversions
import MojoSpec.Parse.MethodValues
import MojoSpec.Parse.NamedMethods
import MojoSpec.Core.Conventions
import MojoSpec.Parse.BracketedIterators
import MojoSpec.Comptime.AskedInits
import MojoSpec.Check.RivalInits
import MojoSpec.Comptime.PlainResults
import MojoSpec.Comptime.NamedMethods
import MojoSpec.Comptime.NamedCalls

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on the arguments of calls. It imports and includes the section of
each module of its area, in reading order, so that a new section changes only
this chapter (#525).
-/

#doc (Manual) "Calls" =>

A call gives its arguments by position or by keyword, may leave out those that
have a default value, and may give any number of them to a parameter written
`*args`. This chapter says which argument each parameter gets, and turns every
call into one that gives exactly one argument for each parameter, in the order
of the parameters. The later chapters only know such calls.

{includeReadable "." MojoGrimoire.Parse.DefaultValues "Default values of parameters" MojoSpec.Parse.DefaultValues (level := 1)}

{includeReadable "." MojoGrimoire.Check.Binding "Binding arguments to parameters" MojoSpec.Check.Binding (level := 1)}

{includeReadable "." MojoGrimoire.Parse.GenericArgs "The arguments of a generic call" MojoSpec.Parse.GenericArgs (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BoundCalls "The types of bound calls" MojoSpec.Parse.BoundCalls (level := 1)}

{includeReadable "." MojoGrimoire.Core.StaticMethods "Static methods of a struct" MojoSpec.Core.StaticMethods (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Callees "Declarations a call may run" MojoSpec.Parse.Callees (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Keywords "Calls with arguments given by keyword" MojoSpec.Parse.Keywords (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PackBody "The body of a function with any number of arguments" MojoSpec.Parse.PackBody (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Packs "Copies of functions with any number of arguments" MojoSpec.Parse.Packs (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.PackValues "All the arguments as one value" MojoSpec.Comptime.PackValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CallShapes "The calls of a program" MojoSpec.Parse.CallShapes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Declares "Variables that a body declares" MojoSpec.Parse.Declares (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InstanceRounds "The instances of a program" MojoSpec.Parse.InstanceRounds (level := 1)}

{includeReadable "." MojoGrimoire.Parse.KeywordPacks "Functions that take arguments by other names" MojoSpec.Parse.KeywordPacks (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PackSyntax "Parameters of a function type" MojoSpec.Parse.PackSyntax (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PackedTuple "Tuples of any types" MojoSpec.Parse.PackedTuple (level := 1)}

{includeReadable "." MojoGrimoire.Core.ReferenceResult "Function types whose result is a reference" MojoSpec.Core.ReferenceResult (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FunctionConversions "Conversions of functions that take any number of arguments" MojoSpec.Parse.FunctionConversions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VariadicValues "Function values that take any number of arguments or return references" MojoSpec.Parse.VariadicValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OriginFunctions "Functions with an origin as values" MojoSpec.Parse.OriginFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CalledOverloads "Overloads of the methods that the language calls" MojoSpec.Parse.CalledOverloads (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OverloadedValues "Overloaded functions as values" MojoSpec.Parse.OverloadedValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TurnedValues "Function values called with names out of order" MojoSpec.Parse.TurnedValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryValues "Functions of the prelude as values" MojoSpec.Parse.LibraryValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StoredFirst "The value of an assignment to a subscript" MojoSpec.Parse.StoredFirst (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ChainPlaces "The places in a chain of assignments" MojoSpec.Parse.ChainPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StoreTargets "Values that no subscript is stored into" MojoSpec.Parse.StoreTargets (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Subscripts "Subscripts with several indices or a keyword" MojoSpec.Parse.Subscripts (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MathTraits "The traits of rounding and division" MojoSpec.Parse.MathTraits (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ManyUpdates "Augmented assignments with several getters or setters" MojoSpec.Parse.ManyUpdates (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IndexerSource "Values that stand for an index" MojoSpec.Parse.IndexerSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IndexNames "Names of the type that takes an index" MojoSpec.Parse.IndexNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BindCalls "Binding every call of a statement" MojoSpec.Parse.BindCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MethodBrackets "Brackets after a method" MojoSpec.Parse.MethodBrackets (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Initializers "The initializers of a struct" MojoSpec.Parse.Initializers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DefaultInits "The initializer that `Defaultable` gives" MojoSpec.Parse.DefaultInits (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OpenConversions "Conversions by initializers with brackets" MojoSpec.Parse.OpenConversions (level := 1)}
{includeReadable "." MojoGrimoire.Parse.LateConversions "Indices converted late" MojoSpec.Parse.LateConversions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MethodValues "Methods by their names" MojoSpec.Parse.MethodValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NamedMethods "Methods that return references as values" MojoSpec.Parse.NamedMethods (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.EqualForOneType "Declarations that a type makes the same" MojoSpec.Comptime.EqualForOneType (level := 1)}

{includeReadable "." MojoGrimoire.Core.Conventions "Conventions that are computed" MojoSpec.Core.Conventions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BracketedIterators "Iterator functions with brackets" MojoSpec.Parse.BracketedIterators (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.AskedInits "Initializers that a trait asks for" MojoSpec.Comptime.AskedInits (level := 1)}

{includeReadable "." MojoGrimoire.Check.RivalInits "Initializers beside those that copy or move" MojoSpec.Check.RivalInits (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.PlainResults "Results that are copies" MojoSpec.Comptime.PlainResults (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.NamedCalls "Calls of a name at compile time" MojoSpec.Comptime.NamedCalls (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.NamedMethods "Methods named without a call" MojoSpec.Comptime.NamedMethods (level := 1)}
