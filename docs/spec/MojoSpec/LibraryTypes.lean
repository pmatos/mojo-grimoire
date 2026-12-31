import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Check.TypeArity
import MojoSpec.Check.HeldTypes
import MojoSpec.Check.HeldBounds
import MojoSpec.Check.CollectionMembers
import MojoSpec.Parse.VariantCreation
import MojoSpec.Comptime.LibraryBrackets
import MojoSpec.Comptime.SizedTypes
import MojoSpec.Parse.BitSets
import MojoSpec.Parse.ArrayCalls
import MojoSpec.Parse.ArraySource
import MojoSpec.Core.ArrayParts
import MojoSpec.Parse.Library
import MojoSpec.Core.AnyTrait
import MojoSpec.Core.Hash
import MojoSpec.Core.VectorHash
import MojoSpec.Core.HashTable
import MojoSpec.Parse.HashTypes
import MojoSpec.Parse.HasherSource
import MojoSpec.Parse.AllocationCalls
import MojoSpec.Parse.AllocationSource
import MojoSpec.Check.OwnedEnds
import MojoSpec.Parse.ArcSource
import MojoSpec.Parse.MaybeSource
import MojoSpec.Parse.OwnerSource
import MojoSpec.Parse.AtomicSource
import MojoSpec.Parse.NoneSource
import MojoSpec.Parse.ComplexSource
import MojoSpec.Parse.DictSource
import MojoSpec.Parse.LayoutArguments
import MojoSpec.Parse.DictTypes
import MojoSpec.Parse.HeldSource
import MojoSpec.Parse.TupleSearch
import MojoSpec.Parse.DictKeys
import MojoSpec.Parse.KeepIf
import MojoSpec.Parse.TakenEntries
import MojoSpec.Parse.EntryNeeds
import MojoSpec.Parse.StaticTupleTypes
import MojoSpec.Parse.DequeSource
import MojoSpec.Parse.LinkedListSource
import MojoSpec.Parse.EndsSource
import MojoSpec.Parse.ClosureEnds
import MojoSpec.Parse.TupleMembers
import MojoSpec.Parse.OptionalMembers
import MojoSpec.Parse.HeapSource
import MojoSpec.Parse.BitSetSource
import MojoSpec.Parse.DequeTypes
import MojoSpec.Parse.VariantTypes
import MojoSpec.Parse.SetSource
import MojoSpec.Parse.CounterSource
import MojoSpec.Parse.LibraryTypes
import MojoSpec.Parse.AppliedMembers
import MojoSpec.Parse.ConstantCollections
import MojoSpec.Check.ParametricMethods
import MojoSpec.Parse.ThroughConstants

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on types of the library. It imports and includes the section of each
module of its area, in reading order, so that a new section changes only this
chapter (#525).
-/

#doc (Manual) "Types of the library" =>

Many types of the standard library are structs like those of a program: a
dictionary, a set, a deque, a shared owner. This chapter gives their
declarations and methods, written in Mojo, and says which of them a program that
names such a type has. The rules of the other chapters then hold for them too.

{includeReadable "." MojoGrimoire.Parse.AppliedMembers "Members of an applied library type" MojoSpec.Parse.AppliedMembers (level := 1)}

{includeReadable "." MojoGrimoire.Check.TypeArity "Arguments in brackets of the types of the library" MojoSpec.Check.TypeArity (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Library "Types written in Mojo" MojoSpec.Parse.Library (level := 1)}

{includeReadable "." MojoGrimoire.Core.Hash "The hash of a value" MojoSpec.Core.Hash (level := 1)}

{includeReadable "." MojoGrimoire.Core.VectorHash "The hash of a vector" MojoSpec.Core.VectorHash (level := 1)}

{includeReadable "." MojoGrimoire.Core.AnyTrait "Parameters of any writer or hasher" MojoSpec.Core.AnyTrait (level := 1)}

{includeReadable "." MojoGrimoire.Core.HashTable "The hash table" MojoSpec.Core.HashTable (level := 1)}

{includeReadable "." MojoGrimoire.Parse.HashTypes "The types of hashers" MojoSpec.Parse.HashTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.HasherSource "The trait Hasher and hash with a hasher" MojoSpec.Parse.HasherSource (level := 1)}

{includeReadable "." MojoGrimoire.Check.OwnedEnds "How owners of values end" MojoSpec.Check.OwnedEnds (level := 1)}

{includeReadable "." MojoGrimoire.Parse.EndsSource "Closures that end what a value holds" MojoSpec.Parse.EndsSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ClosureEnds "Which closures end a value" MojoSpec.Parse.ClosureEnds (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ArcSource "Shared owners" MojoSpec.Parse.ArcSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OwnerSource "Single owners" MojoSpec.Parse.OwnerSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MaybeSource "Places without a value" MojoSpec.Parse.MaybeSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.AllocationSource "Memory of the program's own" MojoSpec.Parse.AllocationSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LayoutArguments "The size of memory" MojoSpec.Parse.LayoutArguments (level := 1)}

{includeReadable "." MojoGrimoire.Parse.AllocationCalls "Asking for memory" MojoSpec.Parse.AllocationCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DictSource "The methods of dictionaries" MojoSpec.Parse.DictSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SetSource "The methods of sets" MojoSpec.Parse.SetSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CounterSource "The methods of counters" MojoSpec.Parse.CounterSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.HeldSource "Types of the library that hold views or pointers" MojoSpec.Parse.HeldSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DictTypes "Declaring the types of dictionaries and sets" MojoSpec.Parse.DictTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TupleSearch "Which values `in` can look for among the elements of a tuple" MojoSpec.Parse.TupleSearch (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DictKeys "Dictionaries from keys" MojoSpec.Parse.DictKeys (level := 1)}

{includeReadable "." MojoGrimoire.Parse.KeepIf "Keeping some pairs of a dictionary" MojoSpec.Parse.KeepIf (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TakenEntries "Taking the pairs out of a dictionary" MojoSpec.Parse.TakenEntries (level := 1)}

{includeReadable "." MojoGrimoire.Parse.EntryNeeds "What methods of entries need" MojoSpec.Parse.EntryNeeds (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VariantTypes "Declaring the types of variants" MojoSpec.Parse.VariantTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VariantCreation "Making a variant" MojoSpec.Parse.VariantCreation (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.SizedTypes "Types with a number" MojoSpec.Comptime.SizedTypes (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LibraryBrackets "Library calls with brackets" MojoSpec.Comptime.LibraryBrackets (level := 1)}

{includeReadable "." MojoGrimoire.Core.ArrayParts "Repeated arrays" MojoSpec.Core.ArrayParts (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ArraySource "Repeating and joining arrays" MojoSpec.Parse.ArraySource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ArrayCalls "Calls that make an array of an array" MojoSpec.Parse.ArrayCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StaticTupleTypes "What static tuples have" MojoSpec.Parse.StaticTupleTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DequeSource "The methods of deques" MojoSpec.Parse.DequeSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LinkedListSource "The methods of linked lists" MojoSpec.Parse.LinkedListSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TupleMembers "Tuples made of tuples" MojoSpec.Parse.TupleMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OptionalMembers "Optional values made of optional values" MojoSpec.Parse.OptionalMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.HeapSource "The methods of heaps" MojoSpec.Parse.HeapSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BitSetSource "The methods of sets of small numbers" MojoSpec.Parse.BitSetSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BitSets "Sets of small numbers" MojoSpec.Parse.BitSets (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DequeTypes "Declaring the types of deques, linked lists, heaps and bit sets" MojoSpec.Parse.DequeTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NoneSource "The type `NoneType`" MojoSpec.Parse.NoneSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ComplexSource "Complex numbers" MojoSpec.Parse.ComplexSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.AtomicSource "Atomic values" MojoSpec.Parse.AtomicSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryTypes "Declaring the types of hashers" MojoSpec.Parse.LibraryTypes (level := 1)}

{includeReadable "." MojoGrimoire.Check.HeldTypes "What a type holds" MojoSpec.Check.HeldTypes (level := 1)}

{includeReadable "." MojoGrimoire.Check.HeldBounds "Methods that need a bound of what a type holds" MojoSpec.Check.HeldBounds (level := 1)}

{includeReadable "." MojoGrimoire.Check.CollectionMembers "The members of the collections" MojoSpec.Check.CollectionMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ConstantCollections "Constants of collections" MojoSpec.Parse.ConstantCollections (level := 1)}

{includeReadable "." MojoGrimoire.Check.ParametricMethods "Methods of the library with parameters of their own" MojoSpec.Check.ParametricMethods (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ThroughConstants "What a type gives through a value" MojoSpec.Parse.ThroughConstants (level := 1)}
