import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.FunctionSource
import MojoSpec.Parse.InputSource
import MojoSpec.Parse.SystemSource
import MojoSpec.Parse.HandleSource
import MojoSpec.Parse.DescriptorSource
import MojoSpec.Parse.FileConstants
import MojoSpec.Parse.Niches
import MojoSpec.Parse.PathLike
import MojoSpec.Parse.ErrorSource
import MojoSpec.Parse.TemporarySource
import MojoSpec.Core.MathNames
import MojoSpec.Parse.MathSource
import MojoSpec.Parse.VectorSource
import MojoSpec.Parse.AssertSource
import MojoSpec.Parse.TestingSource
import MojoSpec.Core.HelperNames
import MojoSpec.Core.AtomicRules
import MojoSpec.Parse.BenchmarkSource
import MojoSpec.Parse.SuiteTokens
import MojoSpec.Parse.BitSource
import MojoSpec.Comptime.ValueBrackets
import MojoSpec.Parse.SortSource
import MojoSpec.Parse.SortClosures
import MojoSpec.Parse.FunctionDefaults
import MojoSpec.Parse.OutputNames
import MojoSpec.Check.LibraryForeign
import MojoSpec.Check.MathTypes
import MojoSpec.Parse.SmallSource
import MojoSpec.Parse.NumericSource
import MojoSpec.Parse.BaseSource
import MojoSpec.Parse.VectorMemorySource
import MojoSpec.Parse.NumberHelperSource
import MojoSpec.Parse.LockSource
import MojoSpec.Parse.LoggerSource
import MojoSpec.Comptime.LibraryExtensions
import MojoSpec.Parse.PropertySource
import MojoSpec.Parse.RandomSource
import MojoSpec.Check.SystemCalls
import MojoSpec.Check.InputCalls
import MojoSpec.Core.SymbolsC
import MojoSpec.Core.SymbolsCRest
import MojoSpec.Core.SymbolsMath
import MojoSpec.Core.Dynamic
import MojoSpec.Check.DynamicCalls
import MojoSpec.Parse.DynamicSource
import MojoSpec.Interp.DynamicCalls

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on functions of the library. It imports and includes the section of each
module of its area, in reading order, so that a new section changes only this
chapter (#525).
-/

#doc (Manual) "Functions of the library" =>

Many functions of the standard library are functions like those of a program:
those of the prelude, those for files and input, those of mathematics, random numbers, asserts
and tests. This chapter gives their declarations, written in Mojo, and says which
of them a program that names such a function has. The rules of the other chapters
then hold for them too.

{includeReadable "." MojoGrimoire.Parse.FunctionSource "The functions of the prelude" MojoSpec.Parse.FunctionSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InputSource "Files, paths, input and arguments" MojoSpec.Parse.InputSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.HandleSource "The type of an open file" MojoSpec.Parse.HandleSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DescriptorSource "File descriptors and pipes" MojoSpec.Parse.DescriptorSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Niches "Optional numbers of files" MojoSpec.Parse.Niches (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FileConstants "The constants of files" MojoSpec.Parse.FileConstants (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SystemSource "Changing files" MojoSpec.Parse.SystemSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PathLike "Values that stand for a path" MojoSpec.Parse.PathLike (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ErrorSource "The library's types of errors" MojoSpec.Parse.ErrorSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TemporarySource "Links and temporary files of the library" MojoSpec.Parse.TemporarySource (level := 1)}

{includeReadable "." MojoGrimoire.Core.MathNames "Functions with some known results" MojoSpec.Core.MathNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MathSource "The functions of std.math" MojoSpec.Parse.MathSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VectorSource "The functions of numbers on vectors" MojoSpec.Parse.VectorSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.AssertSource "The asserts of std.testing" MojoSpec.Parse.AssertSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TestingSource "Test suites and values held back" MojoSpec.Parse.TestingSource (level := 1)}

{includeReadable "." MojoGrimoire.Core.HelperNames "Names that test and measure" MojoSpec.Core.HelperNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BenchmarkSource "Measuring how long a function takes" MojoSpec.Parse.BenchmarkSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SuiteTokens "The functions of a test suite" MojoSpec.Parse.SuiteTokens (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BitSource "The functions of std.bit" MojoSpec.Parse.BitSource (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ValueBrackets "Values in the brackets of library functions" MojoSpec.Comptime.ValueBrackets (level := 1)}

{includeReadable "." MojoGrimoire.Core.AtomicRules "Orderings and scopes of atomic values" MojoSpec.Core.AtomicRules (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SortSource "Sorting" MojoSpec.Parse.SortSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SortClosures "Sorting by a function with captures" MojoSpec.Parse.SortClosures (level := 1)}

{includeReadable "." MojoGrimoire.Parse.FunctionDefaults "Default values of the library's parameters" MojoSpec.Parse.FunctionDefaults (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OutputNames "The names of the output streams" MojoSpec.Parse.OutputNames (level := 1)}

{includeReadable "." MojoGrimoire.Check.LibraryForeign "C functions that the library calls" MojoSpec.Check.LibraryForeign (level := 1)}

{includeReadable "." MojoGrimoire.Check.MathTypes "Types of the functions of numbers" MojoSpec.Check.MathTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.SmallSource "Small functions of the library" MojoSpec.Parse.SmallSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NumericSource "Limits and parts of numbers" MojoSpec.Parse.NumericSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.BaseSource "Base64 and Base16" MojoSpec.Parse.BaseSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.VectorMemorySource "Masked and strided memory access" MojoSpec.Parse.VectorMemorySource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NumberHelperSource "Number helpers" MojoSpec.Parse.NumberHelperSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LockSource "Locks" MojoSpec.Parse.LockSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LoggerSource "The logger" MojoSpec.Parse.LoggerSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.RandomSource "Random numbers of the library" MojoSpec.Parse.RandomSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PropertySource "Property tests" MojoSpec.Parse.PropertySource (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.LibraryExtensions "Methods that extensions give the types of the library" MojoSpec.Comptime.LibraryExtensions (level := 1)}

{includeReadable "." MojoGrimoire.Check.SystemCalls "Signatures of the environment and the clock" MojoSpec.Check.SystemCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.InputCalls "Signatures of the calls on files, input and arguments" MojoSpec.Check.InputCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DynamicSource "Libraries opened while a program runs" MojoSpec.Parse.DynamicSource (level := 1)}

{includeReadable "." MojoGrimoire.Core.Dynamic "Libraries that a program opens" MojoSpec.Core.Dynamic (level := 1)}

{includeReadable "." MojoGrimoire.Core.SymbolsC "The names of the C library, first half" MojoSpec.Core.SymbolsC (level := 1)}

{includeReadable "." MojoGrimoire.Core.SymbolsCRest "The names of the C library, second half" MojoSpec.Core.SymbolsCRest (level := 1)}

{includeReadable "." MojoGrimoire.Core.SymbolsMath "The names of the math library" MojoSpec.Core.SymbolsMath (level := 1)}

{includeReadable "." MojoGrimoire.Check.DynamicCalls "Signatures of the operations on open libraries" MojoSpec.Check.DynamicCalls (level := 1)}

{includeReadable "." MojoGrimoire.Interp.DynamicCalls "What open libraries do" MojoSpec.Interp.DynamicCalls (level := 1)}
