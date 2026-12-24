import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.Lexer
import MojoSpec.Parse.Layout
import MojoSpec.Parse.Decimal
import MojoSpec.Core.Types
import MojoSpec.Core.Origin
import MojoSpec.Core.Turns
import MojoSpec.Core.Formal
import MojoSpec.Core.Tuple
import MojoSpec.Core.Optional
import MojoSpec.Core.Library
import MojoSpec.Core.Conditional
import MojoSpec.Core.Comprehension
import MojoSpec.Core.Dict
import MojoSpec.Core.Decorator
import MojoSpec.Core.Chain
import MojoSpec.Core.Integer
import MojoSpec.Core.IntegerOps
import MojoSpec.Core.Number
import MojoSpec.Core.Float
import MojoSpec.Core.FloatRound
import MojoSpec.Core.FloatNumeric
import MojoSpec.Core.FloatOps
import MojoSpec.Core.FloatRange
import MojoSpec.Core.FloatPowerInt
import MojoSpec.Core.FloatPowerLog
import MojoSpec.Core.FloatPowerExp
import MojoSpec.Core.FloatPower
import MojoSpec.Core.FloatPrint
import MojoSpec.Core.FloatSpecial
import MojoSpec.Core.FloatOperands
import MojoSpec.Core.Callees
import MojoSpec.Core.Syntax
import MojoSpec.Core.Unmade
import MojoSpec.Core.Slice
import MojoSpec.Core.Range
import MojoSpec.Core.RangeType
import MojoSpec.Core.StringCase
import MojoSpec.Core.StringAffix
import MojoSpec.Core.TextRepr
import MojoSpec.Core.TextNumbers
import MojoSpec.Core.TextSearch
import MojoSpec.Core.TextView
import MojoSpec.Core.TextParts
import MojoSpec.Core.TextSplit
import MojoSpec.Core.TextTemplate
import MojoSpec.Core.TextBytes
import MojoSpec.Core.Graphemes
import MojoSpec.Core.StringFormat
import MojoSpec.Core.Comptime
import MojoSpec.Core.Closure
import MojoSpec.Core.Foreign
import MojoSpec.Core.Pattern
import MojoSpec.Core.Program
import MojoSpec.Core.Keywords
import MojoSpec.Core.TextLayout
import MojoSpec.Core.Layout
import MojoSpec.Core.TypeLayout
import MojoSpec.Core.Hash
import MojoSpec.Core.BitFunctions
import MojoSpec.Core.NumberFunctions
import MojoSpec.Core.ParameterText
import MojoSpec.Core.Vector
import MojoSpec.Core.TypeText
import MojoSpec.Core.HashTable
import MojoSpec.Core.Source
import MojoSpec.Core.Equality
import MojoSpec.Core.Way
import MojoSpec.Parse.Words
import MojoSpec.Parse.Parser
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
import MojoSpec.Parse.PointerSyntax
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
import MojoSpec.Parse.Block
import MojoSpec.Parse.Import
import MojoSpec.Parse.ImportForms
import MojoSpec.Parse.ModuleFiles
import MojoSpec.Parse.ModuleItems
import MojoSpec.Parse.ModuleNames
import MojoSpec.Parse.ModuleScopes
import MojoSpec.Parse.ModuleRename
import MojoSpec.Parse.ModuleMembers
import MojoSpec.Parse.JoinedFiles
import MojoSpec.Parse.FunDecl
import MojoSpec.Parse.Decorators
import MojoSpec.Parse.Params
import MojoSpec.Parse.Nested
import MojoSpec.Parse.WriteTo
import MojoSpec.Parse.CaseMember
import MojoSpec.Parse.Stmt
import MojoSpec.Parse.Outside
import MojoSpec.Parse.Declaration
import MojoSpec.Parse.Subset
import MojoSpec.Parse.OutsideMembers
import MojoSpec.Parse.OutsideKeywords
import MojoSpec.Parse.LibraryKeywords
import MojoSpec.Parse.FileWrites
import MojoSpec.Parse.OutsideExpressions
import MojoSpec.Parse.SubsetTyped
import MojoSpec.Parse.LateLiterals
import MojoSpec.Parse.Overloads
import MojoSpec.Parse.SequenceCalls
import MojoSpec.Parse.Defaults
import MojoSpec.Parse.TraitDefaults
import MojoSpec.Parse.Writers
import MojoSpec.Parse.Generics
import MojoSpec.Parse.DefaultValues
import MojoSpec.Check.Binding
import MojoSpec.Parse.BoundCalls
import MojoSpec.Parse.GenericArgs
import MojoSpec.Parse.Callees
import MojoSpec.Parse.Keywords
import MojoSpec.Parse.Subscripts
import MojoSpec.Parse.BindCalls

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on the syntax of programs. It imports and includes the section
of each module of its area, in reading order, so that a new section changes
only this chapter (#525).
-/

#doc (Manual) "Structure" =>

A program is a sequence of declarations: functions, structs, traits,
compile-time constants and imports. This
chapter gives its lexical structure, its abstract syntax, the layout of its
values and the concrete syntax in which a program is written.

{includeReadable "." MojoGrimoire.Parse.Lexer "Lexical structure" MojoSpec.Parse.Lexer (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Layout "Lines, statements and blocks" MojoSpec.Parse.Layout (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Decimal "Decimal floating-point literals" MojoSpec.Parse.Decimal (level := 1)}

{includeReadable "." MojoGrimoire.Core.Types "Names, types, conventions and operators" MojoSpec.Core.Types (level := 1)}

{includeReadable "." MojoGrimoire.Core.Origin "Origins" MojoSpec.Core.Origin (level := 1)}

{includeReadable "." MojoGrimoire.Core.Turns "The order of the arguments of a call" MojoSpec.Core.Turns (level := 1)}

{includeReadable "." MojoGrimoire.Core.Tuple "The types of tuples" MojoSpec.Core.Tuple (level := 1)}

{includeReadable "." MojoGrimoire.Core.Optional "The types of optional values" MojoSpec.Core.Optional (level := 1)}

{includeReadable "." MojoGrimoire.Core.Library "Types that Mojo itself describes" MojoSpec.Core.Library (level := 1)}

{includeReadable "." MojoGrimoire.Core.Conditional "Names for conditional expressions" MojoSpec.Core.Conditional (level := 1)}

{includeReadable "." MojoGrimoire.Core.Comprehension "Names for comprehensions" MojoSpec.Core.Comprehension (level := 1)}

{includeReadable "." MojoGrimoire.Core.Dict "The types of dictionaries" MojoSpec.Core.Dict (level := 1)}

{includeReadable "." MojoGrimoire.Core.Decorator "Decorators" MojoSpec.Core.Decorator (level := 1)}

{includeReadable "." MojoGrimoire.Core.Chain "Chained comparisons" MojoSpec.Core.Chain (level := 1)}

{includeReadable "." MojoGrimoire.Core.Integer "Scalar integer types and conversions" MojoSpec.Core.Integer (level := 1)}

{includeReadable "." MojoGrimoire.Core.IntegerOps "Scalar integer operations" MojoSpec.Core.IntegerOps (level := 1)}

{includeReadable "." MojoGrimoire.Core.Number "Number types" MojoSpec.Core.Number (level := 1)}

{includeReadable "." MojoGrimoire.Core.Float "Floating-point values" MojoSpec.Core.Float (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatRound "Rounding and numeric conversions" MojoSpec.Core.FloatRound (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatNumeric "Floating-point signs and comparisons" MojoSpec.Core.FloatNumeric (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatOps "Floating-point arithmetic" MojoSpec.Core.FloatOps (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPowerInt "Integer powers of floating-point numbers" MojoSpec.Core.FloatPowerInt (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPowerLog "Logarithms for powers" MojoSpec.Core.FloatPowerLog (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPowerExp "Exponentials for powers" MojoSpec.Core.FloatPowerExp (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPower "Floating-point exponents" MojoSpec.Core.FloatPower (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPrint "Printing floating-point numbers" MojoSpec.Core.FloatPrint (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatSpecial "Four-bit and exponent-only floating-point values" MojoSpec.Core.FloatSpecial (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatOperands "Choosing floating-point operands" MojoSpec.Core.FloatOperands (level := 1)}

{includeReadable "." MojoGrimoire.Core.Callees "Callees that name a method" MojoSpec.Core.Callees (level := 1)}

{includeReadable "." MojoGrimoire.Core.Syntax "Places, expressions and statements" MojoSpec.Core.Syntax (level := 1)}

{includeReadable "." MojoGrimoire.Core.Unmade "Values of a variable that dies at once" MojoSpec.Core.Unmade (level := 1)}

{includeReadable "." MojoGrimoire.Core.Slice "Slices" MojoSpec.Core.Slice (level := 1)}

{includeReadable "." MojoGrimoire.Core.Range "Integer ranges" MojoSpec.Core.Range (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatRange "Floating-point ranges" MojoSpec.Core.FloatRange (level := 1)}

{includeReadable "." MojoGrimoire.Core.RangeType "Range types" MojoSpec.Core.RangeType (level := 1)}

{includeReadable "." MojoGrimoire.Core.StringCase "String case conversion" MojoSpec.Core.StringCase (level := 1)}

{includeReadable "." MojoGrimoire.Core.StringAffix "String prefixes and suffixes" MojoSpec.Core.StringAffix (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextRepr "How a text is shown" MojoSpec.Core.TextRepr (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextNumbers "Numbers read from text" MojoSpec.Core.TextNumbers (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextSearch "What a text holds" MojoSpec.Core.TextSearch (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextView "Views of a text" MojoSpec.Core.TextView (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextParts "Parts of a text" MojoSpec.Core.TextParts (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextSplit "Cutting a text" MojoSpec.Core.TextSplit (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextTemplate "T-strings" MojoSpec.Core.TextTemplate (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextBytes "Text read from bytes" MojoSpec.Core.TextBytes (level := 1)}

{includeReadable "." MojoGrimoire.Core.Graphemes "Grapheme clusters" MojoSpec.Core.Graphemes (level := 1)}

{includeReadable "." MojoGrimoire.Core.StringFormat "String templates" MojoSpec.Core.StringFormat (level := 1)}

{includeReadable "." MojoGrimoire.Core.Comptime "Parameters, claims and constants" MojoSpec.Core.Comptime (level := 1)}

{includeReadable "." MojoGrimoire.Core.Pattern "Patterns and types with cases" MojoSpec.Core.Pattern (level := 1)}
{includeReadable "." MojoGrimoire.Core.Foreign "C functions" MojoSpec.Core.Foreign (level := 1)}

{includeReadable "." MojoGrimoire.Core.Program "Functions, structs and programs" MojoSpec.Core.Program (level := 1)}

{includeReadable "." MojoGrimoire.Core.Keywords "Names of arguments and markers of parameters" MojoSpec.Core.Keywords (level := 1)}

{includeReadable "." MojoGrimoire.Core.Formal "Parameters as a call sees them" MojoSpec.Core.Formal (level := 1)}

{includeReadable "." MojoGrimoire.Core.Closure "Functions inside functions" MojoSpec.Core.Closure (level := 1)}

{includeReadable "." MojoGrimoire.Core.TextLayout "Separator and end of written text" MojoSpec.Core.TextLayout (level := 1)}

{includeReadable "." MojoGrimoire.Core.Layout "Byte layout" MojoSpec.Core.Layout (level := 1)}

{includeReadable "." MojoGrimoire.Core.TypeLayout "The layout of each type" MojoSpec.Core.TypeLayout (level := 1)}

{includeReadable "." MojoGrimoire.Core.Hash "The hash of a value" MojoSpec.Core.Hash (level := 1)}

{includeReadable "." MojoGrimoire.Core.NumberFunctions "Functions of numbers" MojoSpec.Core.NumberFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Core.Vector "Vectors of numbers" MojoSpec.Core.Vector (level := 1)}

{includeReadable "." MojoGrimoire.Core.BitFunctions "Functions of the bits of an integer" MojoSpec.Core.BitFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Core.TypeText "The names of types in representations" MojoSpec.Core.TypeText (level := 1)}

{includeReadable "." MojoGrimoire.Core.ParameterText "Numbers in the name of a struct" MojoSpec.Core.ParameterText (level := 1)}

{includeReadable "." MojoGrimoire.Core.HashTable "The hash table" MojoSpec.Core.HashTable (level := 1)}

{includeReadable "." MojoGrimoire.Core.Source "Source syntax and explicit ownership" MojoSpec.Core.Source (level := 1)}

{includeReadable "." MojoGrimoire.Core.Equality "Equality of terms" MojoSpec.Core.Equality (level := 1)}

{includeReadable "." MojoGrimoire.Core.Way "Ways out of a body" MojoSpec.Core.Way (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Words "Names and keywords" MojoSpec.Parse.Words (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Parser "The syntax of types" MojoSpec.Parse.Parser (level := 1)}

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

{includeReadable "." MojoGrimoire.Parse.PointerSyntax "The syntax of pointer types" MojoSpec.Parse.PointerSyntax (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StructSlices "Slices of structs, and lists indexed by a Slice" MojoSpec.Parse.StructSlices (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NamedCalls "Copies, and methods called by the name of a struct" MojoSpec.Parse.NamedCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Unpacking "The syntax of unpacking" MojoSpec.Parse.Unpacking (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Patterns "The syntax of names that a statement binds" MojoSpec.Parse.Patterns (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Comprehension "The syntax of comprehensions" MojoSpec.Parse.Comprehension (level := 1)}

{includeReadable "." MojoGrimoire.Parse.WithForm "The syntax of a with statement" MojoSpec.Parse.WithForm (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Lines "The pieces of a line" MojoSpec.Parse.Lines (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Constants "The syntax of parameters and constants" MojoSpec.Parse.Constants (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Assignment "The syntax of assignments" MojoSpec.Parse.Assignment (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PatternSyntax "The syntax of patterns" MojoSpec.Parse.PatternSyntax (level := 1)}
{includeReadable "." MojoGrimoire.Parse.Nested "The syntax of functions inside functions" MojoSpec.Parse.Nested (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Block "The syntax of statements and blocks" MojoSpec.Parse.Block (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Import "The syntax of imports" MojoSpec.Parse.Import (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Decorators "The syntax of decorators" MojoSpec.Parse.Decorators (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Params "The syntax of parameters" MojoSpec.Parse.Params (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FunDecl "The syntax of function declarations" MojoSpec.Parse.FunDecl (level := 1)}

{includeReadable "." MojoGrimoire.Parse.WriteTo "Writer and hasher parameters" MojoSpec.Parse.WriteTo (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CaseMember "The syntax of the cases of a type" MojoSpec.Parse.CaseMember (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Stmt "The syntax of functions, structs and programs" MojoSpec.Parse.Stmt (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Outside "Excluded constructs" MojoSpec.Parse.Outside (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Declaration "Declarations: signatures and validity" MojoSpec.Parse.Declaration (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Subset "What the subset leaves out" MojoSpec.Parse.Subset (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OutsideMembers "Members not specified yet" MojoSpec.Parse.OutsideMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OutsideKeywords "Keywords outside the subset" MojoSpec.Parse.OutsideKeywords (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LibraryKeywords "Keywords in calls of the standard library" MojoSpec.Parse.LibraryKeywords (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FileWrites "Writing to a file" MojoSpec.Parse.FileWrites (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OutsideExpressions "Members and calls that the types find" MojoSpec.Parse.OutsideExpressions (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SubsetTyped "Statements outside the subset by their types" MojoSpec.Parse.SubsetTyped (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LateLiterals "Literals that a later argument changes" MojoSpec.Parse.LateLiterals (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Overloads "Overloads the subset keeps" MojoSpec.Parse.Overloads (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SequenceCalls "Calls of sequence methods" MojoSpec.Parse.SequenceCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Defaults "Comparison defaults" MojoSpec.Parse.Defaults (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TraitDefaults "Methods from traits" MojoSpec.Parse.TraitDefaults (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Writers "The writers of structs" MojoSpec.Parse.Writers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Generics "Archetypes and instances" MojoSpec.Parse.Generics (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DefaultValues "Default values of parameters" MojoSpec.Parse.DefaultValues (level := 1)}

{includeReadable "." MojoGrimoire.Check.Binding "Binding arguments to parameters" MojoSpec.Check.Binding (level := 1)}

{includeReadable "." MojoGrimoire.Parse.GenericArgs "The arguments of a generic call" MojoSpec.Parse.GenericArgs (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BoundCalls "The types of bound calls" MojoSpec.Parse.BoundCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Callees "Declarations a call may run" MojoSpec.Parse.Callees (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Keywords "Calls with arguments given by keyword" MojoSpec.Parse.Keywords (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Subscripts "Subscripts with several indices or a keyword" MojoSpec.Parse.Subscripts (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BindCalls "Binding every call of a statement" MojoSpec.Parse.BindCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ImportForms "The forms of an import" MojoSpec.Parse.ImportForms (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleFiles "The files of a program" MojoSpec.Parse.ModuleFiles (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleItems "The declarations of a file" MojoSpec.Parse.ModuleItems (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleNames "The names of a module" MojoSpec.Parse.ModuleNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleScopes "Names inside a declaration" MojoSpec.Parse.ModuleScopes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleRename "What each statement binds" MojoSpec.Parse.ModuleRename (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ModuleMembers "The members that a program needs" MojoSpec.Parse.ModuleMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.JoinedFiles "A program of several files" MojoSpec.Parse.JoinedFiles (level := 1)}
