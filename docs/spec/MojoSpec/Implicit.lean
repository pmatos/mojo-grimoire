import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.SelfType
import MojoSpec.Parse.Dispatch
import MojoSpec.Parse.BuiltinNames
import MojoSpec.Parse.TupleTypes
import MojoSpec.Parse.VectorTypes
import MojoSpec.Parse.OptionalTypes
import MojoSpec.Parse.Library
import MojoSpec.Core.Hash
import MojoSpec.Core.HashTable
import MojoSpec.Parse.HashTypes
import MojoSpec.Parse.AllocationCalls
import MojoSpec.Parse.AllocationSource
import MojoSpec.Parse.ArcSource
import MojoSpec.Parse.OwnerSource
import MojoSpec.Parse.AtomicSource
import MojoSpec.Parse.DictSource
import MojoSpec.Parse.LayoutArguments
import MojoSpec.Parse.DictTypes
import MojoSpec.Parse.StaticTupleTypes
import MojoSpec.Parse.DequeSource
import MojoSpec.Parse.LinkedListSource
import MojoSpec.Parse.HeapSource
import MojoSpec.Parse.BitSetSource
import MojoSpec.Parse.DequeTypes
import MojoSpec.Parse.VariantTypes
import MojoSpec.Parse.SetSource
import MojoSpec.Parse.CounterSource
import MojoSpec.Parse.LibraryTypes
import MojoSpec.Parse.IndexOperand
import MojoSpec.Parse.HiddenTypes
import MojoSpec.Parse.Shadows
import MojoSpec.Parse.PreludeFields
import MojoSpec.Parse.Compared
import MojoSpec.Parse.Numbers
import MojoSpec.Parse.Range
import MojoSpec.Parse.TupleValues
import MojoSpec.Parse.VectorValues
import MojoSpec.Parse.VectorCalls
import MojoSpec.Parse.OptionalValues
import MojoSpec.Parse.Hashing
import MojoSpec.Parse.AssertSource
import MojoSpec.Parse.TestingSource
import MojoSpec.Parse.BenchmarkSource
import MojoSpec.Parse.SuiteTokens
import MojoSpec.Parse.BitSource
import MojoSpec.Parse.FunctionSource
import MojoSpec.Parse.InputSource
import MojoSpec.Parse.SystemSource
import MojoSpec.Parse.TemporarySource
import MojoSpec.Parse.MathSource
import MojoSpec.Parse.SortSource
import MojoSpec.Parse.Representation
import MojoSpec.Parse.FunctionDefaults
import MojoSpec.Parse.Functions
import MojoSpec.Parse.DictLoops
import MojoSpec.Parse.Gathered
import MojoSpec.Parse.OwnLoops
import MojoSpec.Parse.DictValues
import MojoSpec.Parse.IteratorSteps
import MojoSpec.Parse.StaticTuples
import MojoSpec.Parse.Deques
import MojoSpec.Parse.Counters
import MojoSpec.Parse.VariantValues
import MojoSpec.Parse.Iterators
import MojoSpec.Parse.IteratorCalls
import MojoSpec.Parse.ListSource
import MojoSpec.Parse.ListCalls
import MojoSpec.Parse.ListConstructors
import MojoSpec.Parse.NamedMembers
import MojoSpec.Parse.String
import MojoSpec.Parse.TextFunctions
import MojoSpec.Parse.TextValues
import MojoSpec.Parse.ForeignTexts
import MojoSpec.Parse.TextTypes
import MojoSpec.Parse.TextLoops
import MojoSpec.Parse.TextIters
import MojoSpec.Parse.ViewTuples
import MojoSpec.Parse.ViewRoots
import MojoSpec.Parse.ShownBytes
import MojoSpec.Parse.TemplateParts
import MojoSpec.Parse.Templates
import MojoSpec.Parse.Conversion
import MojoSpec.Parse.Initializers
import MojoSpec.Parse.DefaultInits
import MojoSpec.Parse.Implicit
import MojoSpec.Parse.Binary
import MojoSpec.Parse.ConditionalTypes
import MojoSpec.Parse.ViewOperators
import MojoSpec.Parse.ViewNames
import MojoSpec.Parse.PointerInfer
import MojoSpec.Parse.PointerOrigins
import MojoSpec.Parse.PointerTemps
import MojoSpec.Parse.GetterCalls
import MojoSpec.Parse.InferExpr
import MojoSpec.Parse.InferFn
import MojoSpec.Parse.BorrowedArgs
import MojoSpec.Parse.RefValues
import MojoSpec.Parse.Loops
import MojoSpec.Parse.LoopElse
import MojoSpec.Parse.RunsCall
import MojoSpec.Parse.BareTypes
import MojoSpec.Parse.InferStmt
import MojoSpec.Parse.KeptTargets
import MojoSpec.Parse.InferUnpack
import MojoSpec.Parse.InferLine
import MojoSpec.Parse.UnreadPlaces
import MojoSpec.Parse.WholeValues
import MojoSpec.Parse.CopyCalls
import MojoSpec.Parse.LateFields
import MojoSpec.Parse.ConversionOrder
import MojoSpec.Parse.Hoist
import MojoSpec.Parse.WriteBack
import MojoSpec.Parse.Assigned
import MojoSpec.Parse.TargetNames
import MojoSpec.Parse.ViewConditional
import MojoSpec.Parse.Lowering
import MojoSpec.Parse.ComprehensionKinds
import MojoSpec.Parse.Conditionals
import MojoSpec.Parse.ComprehensionTypes
import MojoSpec.Parse.ConditionalStmts
import MojoSpec.Parse.InferRounds
import MojoSpec.Parse.With
import MojoSpec.Parse.Infer
import MojoSpec.Parse.InferOne
import MojoSpec.Parse.WriteTargets
import MojoSpec.Parse.NeverReturns
import MojoSpec.Parse.StandingLiterals

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on what a program leaves implicit. It imports and includes the
section of each module of its area, in reading order, so that a new section
changes only this chapter (#525).
-/

#doc (Manual) "What a program leaves implicit" =>

A program leaves some things implicit: the type of a variable declared
without one, the type of a literal, the struct that `Self` names, and the
method that an operator on a struct calls. This chapter makes them
explicit, so that the later chapters see only programs that write them out.

{includeReadable "." MojoGrimoire.Parse.SelfType "Self in fields and methods" MojoSpec.Parse.SelfType (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Dispatch "Operators on structs" MojoSpec.Parse.Dispatch (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BuiltinNames "Builtin names that a struct takes" MojoSpec.Parse.BuiltinNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TupleTypes "Declarations of tuple types" MojoSpec.Parse.TupleTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VectorTypes "Declarations of vector types" MojoSpec.Parse.VectorTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OptionalTypes "The members of optional values" MojoSpec.Parse.OptionalTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Library "Types written in Mojo" MojoSpec.Parse.Library (level := 1)}

{includeReadable "." MojoGrimoire.Core.Hash "The hash of a value" MojoSpec.Core.Hash (level := 1)}

{includeReadable "." MojoGrimoire.Core.HashTable "The hash table" MojoSpec.Core.HashTable (level := 1)}

{includeReadable "." MojoGrimoire.Parse.HashTypes "The types of hashers" MojoSpec.Parse.HashTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ArcSource "Shared owners" MojoSpec.Parse.ArcSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OwnerSource "Single owners" MojoSpec.Parse.OwnerSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.AllocationSource "Memory of the program's own" MojoSpec.Parse.AllocationSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LayoutArguments "The size of memory" MojoSpec.Parse.LayoutArguments (level := 1)}

{includeReadable "." MojoGrimoire.Parse.AllocationCalls "Asking for memory" MojoSpec.Parse.AllocationCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DictSource "The methods of dictionaries" MojoSpec.Parse.DictSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SetSource "The methods of sets" MojoSpec.Parse.SetSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CounterSource "The methods of counters" MojoSpec.Parse.CounterSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DictTypes "Declaring the types of dictionaries and sets" MojoSpec.Parse.DictTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VariantTypes "Declaring the types of variants" MojoSpec.Parse.VariantTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StaticTupleTypes "What static tuples have" MojoSpec.Parse.StaticTupleTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DequeSource "The methods of deques" MojoSpec.Parse.DequeSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LinkedListSource "The methods of linked lists" MojoSpec.Parse.LinkedListSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.HeapSource "The methods of heaps" MojoSpec.Parse.HeapSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BitSetSource "The methods of sets of small numbers" MojoSpec.Parse.BitSetSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DequeTypes "Declaring the types of deques, linked lists, heaps and bit sets" MojoSpec.Parse.DequeTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.AtomicSource "Atomic values" MojoSpec.Parse.AtomicSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryTypes "Declaring the types of hashers" MojoSpec.Parse.LibraryTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IndexOperand "Scalar index operands" MojoSpec.Parse.IndexOperand (level := 1)}

{includeReadable "." MojoGrimoire.Parse.HiddenTypes "Types that a variable hides" MojoSpec.Parse.HiddenTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PreludeFields "Fields of the type List" MojoSpec.Parse.PreludeFields (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Shadows "Declarations that shadow a variable" MojoSpec.Parse.Shadows (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Numbers "The types of integer literals" MojoSpec.Parse.Numbers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Compared "Expected types of literals" MojoSpec.Parse.Compared (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Range "Inference of range values" MojoSpec.Parse.Range (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TupleValues "Tuple values" MojoSpec.Parse.TupleValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VectorValues "Values that become vectors" MojoSpec.Parse.VectorValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VectorCalls "Expressions with vectors" MojoSpec.Parse.VectorCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OptionalValues "Optional values" MojoSpec.Parse.OptionalValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Hashing "Hashing a value" MojoSpec.Parse.Hashing (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FunctionSource "The functions of the prelude" MojoSpec.Parse.FunctionSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InputSource "Files, paths, input and arguments" MojoSpec.Parse.InputSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SystemSource "Changing files, and the output streams" MojoSpec.Parse.SystemSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TemporarySource "Links and temporary files of the library" MojoSpec.Parse.TemporarySource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MathSource "The functions of std.math" MojoSpec.Parse.MathSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.AssertSource "The asserts of std.testing" MojoSpec.Parse.AssertSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TestingSource "Test suites and values held back" MojoSpec.Parse.TestingSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BenchmarkSource "Measuring how long a function takes" MojoSpec.Parse.BenchmarkSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SuiteTokens "The functions of a test suite" MojoSpec.Parse.SuiteTokens (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BitSource "The functions of std.bit" MojoSpec.Parse.BitSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SortSource "Sorting" MojoSpec.Parse.SortSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Representation "Representations" MojoSpec.Parse.Representation (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FunctionDefaults "Default values of the library's parameters" MojoSpec.Parse.FunctionDefaults (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Functions "Calls of the prelude's functions" MojoSpec.Parse.Functions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DictValues "Dictionary and set literals" MojoSpec.Parse.DictValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IteratorSteps "The steps of an iterator" MojoSpec.Parse.IteratorSteps (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VariantValues "Reading and asking variants" MojoSpec.Parse.VariantValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StaticTuples "Making and asking static tuples" MojoSpec.Parse.StaticTuples (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Deques "Making deques and linked lists" MojoSpec.Parse.Deques (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Counters "Making counters" MojoSpec.Parse.Counters (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Iterators "Loops over iterators of iterators" MojoSpec.Parse.Iterators (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IteratorCalls "Calls that make iterators" MojoSpec.Parse.IteratorCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ListSource "Lists written in the language" MojoSpec.Parse.ListSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ListCalls "The operators of a list" MojoSpec.Parse.ListCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ListConstructors "The constructors of a list by keyword" MojoSpec.Parse.ListConstructors (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NamedMembers "Members called by their names" MojoSpec.Parse.NamedMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InferFn "Inference of function values" MojoSpec.Parse.InferFn (level := 1)}

{includeReadable "." MojoGrimoire.Parse.String "Choosing String operations" MojoSpec.Parse.String (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TextFunctions "Functions of a text" MojoSpec.Parse.TextFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TextValues "A text where a view is expected" MojoSpec.Parse.TextValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ForeignTexts "Uses of texts for C" MojoSpec.Parse.ForeignTexts (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TextTypes "The type of a view of a literal" MojoSpec.Parse.TextTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TextLoops "Loops over a text" MojoSpec.Parse.TextLoops (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TextIters "Functions of an iterator over a text" MojoSpec.Parse.TextIters (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ViewTuples "Loops over views side by side" MojoSpec.Parse.ViewTuples (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ViewRoots "The origin of the views in a comprehension" MojoSpec.Parse.ViewRoots (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ShownBytes "Changes of bytes that a text shows" MojoSpec.Parse.ShownBytes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TemplateParts "What a t-string writes" MojoSpec.Parse.TemplateParts (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Templates "T-strings that a variable holds" MojoSpec.Parse.Templates (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Conversion "Conversions" MojoSpec.Parse.Conversion (level := 1)}
{includeReadable "." MojoGrimoire.Parse.Initializers "The initializers of a struct" MojoSpec.Parse.Initializers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DefaultInits "The initializer that `Defaultable` gives" MojoSpec.Parse.DefaultInits (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Implicit "Implicit conversions" MojoSpec.Parse.Implicit (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Binary "Choosing a binary operation" MojoSpec.Parse.Binary (level := 1)}
{includeReadable "." MojoGrimoire.Parse.ConditionalTypes "The type of a conditional expression" MojoSpec.Parse.ConditionalTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ViewOperators "Comparing views" MojoSpec.Parse.ViewOperators (level := 1)}
{includeReadable "." MojoGrimoire.Parse.GetterCalls "Which getter and which setter a place calls" MojoSpec.Parse.GetterCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InferExpr "Type inference in expressions" MojoSpec.Parse.InferExpr (level := 1)}

{includeReadable "." MojoGrimoire.Parse.RunsCall "Operands that run a call" MojoSpec.Parse.RunsCall (level := 1)}

{includeReadable "." MojoGrimoire.Parse.WriteTargets "Destinations of writes" MojoSpec.Parse.WriteTargets (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StandingLiterals "Literals that give a value" MojoSpec.Parse.StandingLiterals (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BorrowedArgs "Transfers that a call borrows" MojoSpec.Parse.BorrowedArgs (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NeverReturns "Calls that never return" MojoSpec.Parse.NeverReturns (level := 1)}

{includeReadable "." MojoGrimoire.Parse.RefValues "References bound to values" MojoSpec.Parse.RefValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Loops "Traversals" MojoSpec.Parse.Loops (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DictLoops "Loops over dictionaries, sets and deques" MojoSpec.Parse.DictLoops (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OwnLoops "Loops over iterators of the program" MojoSpec.Parse.OwnLoops (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LoopElse "The else block of a loop" MojoSpec.Parse.LoopElse (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BareTypes "Types written without parameters" MojoSpec.Parse.BareTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Gathered "A list of what an iterable gives" MojoSpec.Parse.Gathered (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InferStmt "The types of simple statements" MojoSpec.Parse.InferStmt (level := 1)}

{includeReadable "." MojoGrimoire.Parse.KeptTargets "What the places of a pattern keep" MojoSpec.Parse.KeptTargets (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InferUnpack "The types of unpacking" MojoSpec.Parse.InferUnpack (level := 1)}

{includeReadable "." MojoGrimoire.Parse.UnreadPlaces "Statements that only name a place" MojoSpec.Parse.UnreadPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Parse.WholeValues "Transfers of whole values" MojoSpec.Parse.WholeValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CopyCalls "Copies and moves by keyword" MojoSpec.Parse.CopyCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InferLine "One statement in its block" MojoSpec.Parse.InferLine (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LateFields "When a field of a subscript is read" MojoSpec.Parse.LateFields (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ConversionOrder "When arguments are converted" MojoSpec.Parse.ConversionOrder (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Assigned "Expressions that assign" MojoSpec.Parse.Assigned (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TargetNames "The scope of a comprehension" MojoSpec.Parse.TargetNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ViewConditional "Conditional expressions of views" MojoSpec.Parse.ViewConditional (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Lowering "Statements before a statement" MojoSpec.Parse.Lowering (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Hoist "Operands evaluated before their operation" MojoSpec.Parse.Hoist (level := 1)}

{includeReadable "." MojoGrimoire.Parse.WriteBack "Changing a part of a subscript" MojoSpec.Parse.WriteBack (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ComprehensionKinds "What a comprehension builds" MojoSpec.Parse.ComprehensionKinds (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Conditionals "The value of a conditional expression" MojoSpec.Parse.Conditionals (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ComprehensionTypes "The type of a comprehension" MojoSpec.Parse.ComprehensionTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ConditionalStmts "Statements with conditional expressions" MojoSpec.Parse.ConditionalStmts (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InferRounds "Declarations that a body needs" MojoSpec.Parse.InferRounds (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ViewNames "The values that views show" MojoSpec.Parse.ViewNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PointerInfer "The types of pointers" MojoSpec.Parse.PointerInfer (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PointerOrigins "Origins that a function declares" MojoSpec.Parse.PointerOrigins (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PointerTemps "Values that a returned pointer may point to" MojoSpec.Parse.PointerTemps (level := 1)}

{includeReadable "." MojoGrimoire.Parse.With "What a with statement does" MojoSpec.Parse.With (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Infer "Type inference" MojoSpec.Parse.Infer (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InferOne "Inference of one function" MojoSpec.Parse.InferOne (level := 1)}
