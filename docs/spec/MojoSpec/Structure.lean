import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.Lexer
import MojoSpec.Parse.Layout
import MojoSpec.Parse.PlainLines
import MojoSpec.Parse.EllipsisValues
import MojoSpec.Parse.Decimal
import MojoSpec.Core.Names
import MojoSpec.Core.Types
import MojoSpec.Core.Origin
import MojoSpec.Core.Held
import MojoSpec.Core.Turns
import MojoSpec.Core.Formal
import MojoSpec.Core.Tuple
import MojoSpec.Core.TypeValue
import MojoSpec.Core.Optional
import MojoSpec.Core.IteratorGenerics
import MojoSpec.Core.Library
import MojoSpec.Core.Conditional
import MojoSpec.Core.Comprehension
import MojoSpec.Core.Dict
import MojoSpec.Core.Decorator
import MojoSpec.Core.Chain
import MojoSpec.Core.FloatRange
import MojoSpec.Core.Callees
import MojoSpec.Core.Syntax
import MojoSpec.Core.Moves
import MojoSpec.Core.MadeCopies
import MojoSpec.Core.Unmade
import MojoSpec.Core.Slice
import MojoSpec.Core.Range
import MojoSpec.Core.RangeType
import MojoSpec.Core.StringCase
import MojoSpec.Core.StringAffix
import MojoSpec.Core.TextRepr
import MojoSpec.Core.TextNumbers
import MojoSpec.Core.TextPieces
import MojoSpec.Core.TextView
import MojoSpec.Core.TextParts
import MojoSpec.Core.TextBytes
import MojoSpec.Core.Graphemes
import MojoSpec.Core.Comptime
import MojoSpec.Core.Closure
import MojoSpec.Core.Foreign
import MojoSpec.Core.ForeignLayout
import MojoSpec.Core.Raising
import MojoSpec.Core.Pattern
import MojoSpec.Core.Program
import MojoSpec.Core.DeclOrder
import MojoSpec.Core.ProgramFacts
import MojoSpec.Core.OptOut
import MojoSpec.Core.WrittenValue
import MojoSpec.Core.Keywords
import MojoSpec.Core.Getters
import MojoSpec.Core.LoopNames
import MojoSpec.Core.Pack
import MojoSpec.Core.TextLayout
import MojoSpec.Core.Layout
import MojoSpec.Core.TypeLayout
import MojoSpec.Core.ParameterText
import MojoSpec.Core.TypeText
import MojoSpec.Core.Source
import MojoSpec.Core.Equality
import MojoSpec.Core.Way
import MojoSpec.Parse.Words
import MojoSpec.Parse.Parser
import MojoSpec.Parse.ViewSyntax
import MojoSpec.Parse.Operators
import MojoSpec.Parse.Brackets
import MojoSpec.Parse.CollectionArguments
import MojoSpec.Parse.ArgNames
import MojoSpec.Parse.Term
import MojoSpec.Parse.Expr
import MojoSpec.Parse.WrittenIndex
import MojoSpec.Parse.RefCalls
import MojoSpec.Parse.Slices
import MojoSpec.Parse.SliceTypes
import MojoSpec.Parse.SliceKinds
import MojoSpec.Parse.SliceChoice
import MojoSpec.Parse.PointerSyntax
import MojoSpec.Parse.Orderings
import MojoSpec.Parse.StructSlices
import MojoSpec.Parse.NamedCalls
import MojoSpec.Parse.Unpacking
import MojoSpec.Parse.Patterns
import MojoSpec.Parse.Comprehension
import MojoSpec.Parse.WithForm
import MojoSpec.Parse.Lines
import MojoSpec.Parse.Constants
import MojoSpec.Parse.Assignment
import MojoSpec.Parse.PatternSyntax
import MojoSpec.Parse.PlainType
import MojoSpec.Parse.TypeExpression
import MojoSpec.Parse.Block
import MojoSpec.Parse.Import
import MojoSpec.Parse.LibraryFiles
import MojoSpec.Parse.LibraryPackages
import MojoSpec.Parse.Vectorize
import MojoSpec.Parse.OriginMembers
import MojoSpec.Parse.FunDecl
import MojoSpec.Parse.Decorators
import MojoSpec.Parse.Params
import MojoSpec.Parse.Nested
import MojoSpec.Parse.CaseMember
import MojoSpec.Parse.Stmt
import MojoSpec.Parse.StructMembers
import MojoSpec.Parse.Outside
import MojoSpec.Parse.Declaration
import MojoSpec.Parse.OpenTypeLines
import MojoSpec.Parse.PatternLines
import MojoSpec.Parse.Subset
import MojoSpec.Parse.OutsideMembers
import MojoSpec.Parse.TypeConstants
import MojoSpec.Parse.OutsidePointers
import MojoSpec.Parse.OutsideKeywords
import MojoSpec.Parse.LibraryKeywords
import MojoSpec.Parse.FileWrites
import MojoSpec.Parse.OutsideExpressions
import MojoSpec.Parse.OutsideStatements
import MojoSpec.Parse.UndeclaredNames
import MojoSpec.Parse.SubsetTyped
import MojoSpec.Parse.LateLiterals
import MojoSpec.Parse.Overloads
import MojoSpec.Parse.OverloadCalls
import MojoSpec.Parse.ValueTransfer
import MojoSpec.Parse.SequenceCalls
import MojoSpec.Parse.Defaults
import MojoSpec.Parse.TraitDefaults
import MojoSpec.Parse.CallNames
import MojoSpec.Parse.Generics
import MojoSpec.Parse.GenericCopies
import MojoSpec.Parse.Raised
import MojoSpec.Parse.Handlers

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on the syntax of programs, with the sections of its modules in
reading order.
-/

#doc (Manual) "Structure" =>

A program is a sequence of declarations: functions, structs, traits,
compile-time constants and imports. This
chapter gives its lexical structure, its abstract syntax, the layout of its
values and the concrete syntax in which a program is written.

{includeReadable "." MojoGrimoire.Parse.Lexer "Lexical structure" MojoSpec.Parse.Lexer (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Layout "Lines, statements and blocks" MojoSpec.Parse.Layout (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PlainLines "Lines that mean nothing" MojoSpec.Parse.PlainLines (level := 1)}

{includeReadable "." MojoGrimoire.Parse.EllipsisValues "The value ..." MojoSpec.Parse.EllipsisValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Decimal "Decimal floating-point literals" MojoSpec.Parse.Decimal (level := 1)}

{includeReadable "." MojoGrimoire.Core.Names "Names" MojoSpec.Core.Names (level := 1)}

{includeReadable "." MojoGrimoire.Core.Types "Types, conventions and operators" MojoSpec.Core.Types (level := 1)}

{includeReadable "." MojoGrimoire.Core.Origin "Origins" MojoSpec.Core.Origin (level := 1)}

{includeReadable "." MojoGrimoire.Core.Held "Structs with origin parameters" MojoSpec.Core.Held (level := 1)}

{includeReadable "." MojoGrimoire.Core.Turns "The order of the arguments of a call" MojoSpec.Core.Turns (level := 1)}

{includeReadable "." MojoGrimoire.Core.Tuple "The types of tuples" MojoSpec.Core.Tuple (level := 1)}

{includeReadable "." MojoGrimoire.Core.TypeValue "The names of types as values" MojoSpec.Core.TypeValue (level := 1)}

{includeReadable "." MojoGrimoire.Core.Optional "The types of optional values" MojoSpec.Core.Optional (level := 1)}

{includeReadable "." MojoGrimoire.Core.IteratorGenerics "The types of iterators" MojoSpec.Core.IteratorGenerics (level := 1)}

{includeReadable "." MojoGrimoire.Core.Library "Types that Mojo itself describes" MojoSpec.Core.Library (level := 1)}

{includeReadable "." MojoGrimoire.Core.Conditional "Names for conditional expressions" MojoSpec.Core.Conditional (level := 1)}

{includeReadable "." MojoGrimoire.Core.Comprehension "Names for comprehensions" MojoSpec.Core.Comprehension (level := 1)}

{includeReadable "." MojoGrimoire.Core.Dict "The types of dictionaries" MojoSpec.Core.Dict (level := 1)}

{includeReadable "." MojoGrimoire.Core.Decorator "Decorators" MojoSpec.Core.Decorator (level := 1)}

{includeReadable "." MojoGrimoire.Core.Chain "Chained comparisons" MojoSpec.Core.Chain (level := 1)}

{includeReadable "." MojoGrimoire.Core.Callees "Callees that name a method" MojoSpec.Core.Callees (level := 1)}

{includeReadable "." MojoGrimoire.Core.Syntax "Places, expressions and statements" MojoSpec.Core.Syntax (level := 1)}

{includeReadable "." MojoGrimoire.Core.Moves "Moves at a last use, as they are written" MojoSpec.Core.Moves (level := 1)}

{includeReadable "." MojoGrimoire.Core.MadeCopies "Values made from another by keyword" MojoSpec.Core.MadeCopies (level := 1)}

{includeReadable "." MojoGrimoire.Core.Unmade "Values of a variable that dies at once" MojoSpec.Core.Unmade (level := 1)}

{includeReadable "." MojoGrimoire.Core.Slice "Slices" MojoSpec.Core.Slice (level := 1)}

{includeReadable "." MojoGrimoire.Core.Range "Integer ranges" MojoSpec.Core.Range (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatRange "Floating-point ranges" MojoSpec.Core.FloatRange (level := 1)}

{includeReadable "." MojoGrimoire.Core.RangeType "Range types" MojoSpec.Core.RangeType (level := 1)}

{includeReadable "." MojoGrimoire.Core.StringCase "String case conversion" MojoSpec.Core.StringCase (level := 1)}

{includeReadable "." MojoGrimoire.Core.StringAffix "String prefixes and suffixes" MojoSpec.Core.StringAffix (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextRepr "How a text is shown" MojoSpec.Core.TextRepr (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextNumbers "Numbers read from text" MojoSpec.Core.TextNumbers (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextPieces "The pieces of a number" MojoSpec.Core.TextPieces (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextView "Views of a text" MojoSpec.Core.TextView (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextParts "Parts of a text" MojoSpec.Core.TextParts (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextBytes "Text read from bytes" MojoSpec.Core.TextBytes (level := 1)}

{includeReadable "." MojoGrimoire.Core.Graphemes "Grapheme clusters" MojoSpec.Core.Graphemes (level := 1)}

{includeReadable "." MojoGrimoire.Core.Comptime "Parameters, claims and constants" MojoSpec.Core.Comptime (level := 1)}

{includeReadable "." MojoGrimoire.Core.Pattern "Patterns and types with cases" MojoSpec.Core.Pattern (level := 1)}
{includeReadable "." MojoGrimoire.Core.Foreign "C functions" MojoSpec.Core.Foreign (level := 1)}

{includeReadable "." MojoGrimoire.Core.ForeignLayout "How values cross to C" MojoSpec.Core.ForeignLayout (level := 1)}

{includeReadable "." MojoGrimoire.Core.Raising "Types of errors" MojoSpec.Core.Raising (level := 1)}

{includeReadable "." MojoGrimoire.Core.Program "Functions, structs and programs" MojoSpec.Core.Program (level := 1)}

{includeReadable "." MojoGrimoire.Core.DeclOrder "The order of declarations" MojoSpec.Core.DeclOrder (level := 1)}

{includeReadable "." MojoGrimoire.Core.ProgramFacts "Facts about a whole program" MojoSpec.Core.ProgramFacts (level := 1)}

{includeReadable "." MojoGrimoire.Core.OptOut "Traits that a struct opts out of" MojoSpec.Core.OptOut (level := 1)}

{includeReadable "." MojoGrimoire.Core.WrittenValue "Values where a name must stand" MojoSpec.Core.WrittenValue (level := 1)}

{includeReadable "." MojoGrimoire.Core.Keywords "Names of arguments and markers of parameters" MojoSpec.Core.Keywords (level := 1)}

{includeReadable "." MojoGrimoire.Core.Getters "Methods that read and write a part of a value" MojoSpec.Core.Getters (level := 1)}

{includeReadable "." MojoGrimoire.Core.LoopNames "The element of a loop" MojoSpec.Core.LoopNames (level := 1)}

{includeReadable "." MojoGrimoire.Core.Pack "Parameters that take any number of arguments" MojoSpec.Core.Pack (level := 1)}

{includeReadable "." MojoGrimoire.Core.Formal "Parameters as a call sees them" MojoSpec.Core.Formal (level := 1)}

{includeReadable "." MojoGrimoire.Core.Closure "Functions inside functions" MojoSpec.Core.Closure (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextLayout "Separator and end of written text" MojoSpec.Core.TextLayout (level := 1)}

{includeReadable "." MojoGrimoire.Core.Layout "Byte layout" MojoSpec.Core.Layout (level := 1)}

{includeReadable "." MojoGrimoire.Core.TypeLayout "The layout of each type" MojoSpec.Core.TypeLayout (level := 1)}

{includeReadable "." MojoGrimoire.Core.TypeText "The names of types in representations" MojoSpec.Core.TypeText (level := 1)}

{includeReadable "." MojoGrimoire.Core.ParameterText "Numbers in the name of a struct" MojoSpec.Core.ParameterText (level := 1)}

{includeReadable "." MojoGrimoire.Core.Source "Source syntax and explicit ownership" MojoSpec.Core.Source (level := 1)}

{includeReadable "." MojoGrimoire.Core.Equality "Equality of terms" MojoSpec.Core.Equality (level := 1)}

{includeReadable "." MojoGrimoire.Core.Way "Ways out of a body" MojoSpec.Core.Way (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Words "Names and keywords" MojoSpec.Parse.Words (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TypeExpression "Expressions in the place of a type" MojoSpec.Parse.TypeExpression (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Parser "The syntax of types" MojoSpec.Parse.Parser (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ViewSyntax "The syntax of views" MojoSpec.Parse.ViewSyntax (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Operators "Operators and scalar types" MojoSpec.Parse.Operators (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Brackets "The syntax of arguments in brackets" MojoSpec.Parse.Brackets (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CollectionArguments "Variables named List or Array" MojoSpec.Parse.CollectionArguments (level := 1)}

{includeReadable "." MojoGrimoire.Parse.RefCalls "Fields of calls that return references" MojoSpec.Parse.RefCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ArgNames "The syntax of arguments given by keyword" MojoSpec.Parse.ArgNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Term "What a postfix chain reads" MojoSpec.Parse.Term (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Expr "The syntax of expressions" MojoSpec.Parse.Expr (level := 1)}

{includeReadable "." MojoGrimoire.Parse.WrittenIndex "Indices in annotations" MojoSpec.Parse.WrittenIndex (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Slices "The syntax of slices" MojoSpec.Parse.Slices (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SliceTypes "The type Slice" MojoSpec.Parse.SliceTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SliceKinds "Contiguous and strided slices" MojoSpec.Parse.SliceKinds (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SliceChoice "The type that a written slice takes" MojoSpec.Parse.SliceChoice (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PointerSyntax "The syntax of pointer types" MojoSpec.Parse.PointerSyntax (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Orderings "The syntax of orderings" MojoSpec.Parse.Orderings (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StructSlices "Slices of structs, and lists indexed by a Slice" MojoSpec.Parse.StructSlices (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NamedCalls "Copies, and methods called by the name of a struct" MojoSpec.Parse.NamedCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Unpacking "The syntax of unpacking" MojoSpec.Parse.Unpacking (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Patterns "The syntax of names that a statement binds" MojoSpec.Parse.Patterns (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Comprehension "The syntax of comprehensions" MojoSpec.Parse.Comprehension (level := 1)}

{includeReadable "." MojoGrimoire.Parse.WithForm "The syntax of a with statement" MojoSpec.Parse.WithForm (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Lines "The pieces of a line" MojoSpec.Parse.Lines (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Constants "The syntax of parameters and constants" MojoSpec.Parse.Constants (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Assignment "The syntax of assignments" MojoSpec.Parse.Assignment (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PlainType "Types that nothing goes on from" MojoSpec.Parse.PlainType (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PatternSyntax "The syntax of patterns" MojoSpec.Parse.PatternSyntax (level := 1)}
{includeReadable "." MojoGrimoire.Parse.Nested "The syntax of functions inside functions" MojoSpec.Parse.Nested (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Block "The syntax of statements and blocks" MojoSpec.Parse.Block (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Import "The syntax of imports" MojoSpec.Parse.Import (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryPackages "All modules of the library" MojoSpec.Parse.LibraryPackages (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryFiles "The modules of the library that are files" MojoSpec.Parse.LibraryFiles (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OriginMembers "Members that are the same for every origin" MojoSpec.Parse.OriginMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Decorators "The syntax of decorators" MojoSpec.Parse.Decorators (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Params "The syntax of parameters" MojoSpec.Parse.Params (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FunDecl "The syntax of function declarations" MojoSpec.Parse.FunDecl (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CaseMember "The syntax of the cases of a type" MojoSpec.Parse.CaseMember (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StructMembers "The traits and members of a struct" MojoSpec.Parse.StructMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Stmt "The syntax of functions, structs and programs" MojoSpec.Parse.Stmt (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Outside "Excluded constructs" MojoSpec.Parse.Outside (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Declaration "Declarations: signatures and validity" MojoSpec.Parse.Declaration (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OpenTypeLines "Types that need compile-time code" MojoSpec.Parse.OpenTypeLines (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PatternLines "Patterns that need compile-time code" MojoSpec.Parse.PatternLines (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Subset "What the subset leaves out" MojoSpec.Parse.Subset (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OutsideMembers "Members not specified yet" MojoSpec.Parse.OutsideMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TypeConstants "What a type alone gives" MojoSpec.Parse.TypeConstants (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OutsidePointers "Pointers outside the subset" MojoSpec.Parse.OutsidePointers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OutsideKeywords "Keywords outside the subset" MojoSpec.Parse.OutsideKeywords (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryKeywords "Keywords in calls of the standard library" MojoSpec.Parse.LibraryKeywords (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FileWrites "Writing to a file" MojoSpec.Parse.FileWrites (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OutsideExpressions "Members and calls that the types find" MojoSpec.Parse.OutsideExpressions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OutsideStatements "One statement outside the subset by its types" MojoSpec.Parse.OutsideStatements (level := 1)}

{includeReadable "." MojoGrimoire.Parse.UndeclaredNames "Names that nothing declares" MojoSpec.Parse.UndeclaredNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SubsetTyped "Statements outside the subset by their types" MojoSpec.Parse.SubsetTyped (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LateLiterals "Literals that a later argument changes" MojoSpec.Parse.LateLiterals (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Overloads "Overloads the subset keeps" MojoSpec.Parse.Overloads (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OverloadCalls "Calls of overloads" MojoSpec.Parse.OverloadCalls (level := 1)}
{includeReadable "." MojoGrimoire.Parse.ValueTransfer "Transfers out of values" MojoSpec.Parse.ValueTransfer (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SequenceCalls "Calls of sequence methods" MojoSpec.Parse.SequenceCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Defaults "Comparison defaults" MojoSpec.Parse.Defaults (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TraitDefaults "Methods from traits" MojoSpec.Parse.TraitDefaults (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CallNames "The names that a body calls" MojoSpec.Parse.CallNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Generics "Archetypes and instances" MojoSpec.Parse.Generics (level := 1)}

{includeReadable "." MojoGrimoire.Parse.GenericCopies "What an instance copies" MojoSpec.Parse.GenericCopies (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Raised "What a statement can raise" MojoSpec.Parse.Raised (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Handlers "Handlers and raise" MojoSpec.Parse.Handlers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Vectorize "Calls of vectorize" MojoSpec.Parse.Vectorize (level := 1)}
