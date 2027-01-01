import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Reference
import MojoSpec.Structure
import MojoSpec.Numbers
import MojoSpec.InlineMlir
import MojoSpec.LibraryTypes
import MojoSpec.Calls
import MojoSpec.SeveralFiles
import MojoSpec.Extensions
import MojoSpec.Comptime
import MojoSpec.ComptimeTraits
import MojoSpec.Closures
import MojoSpec.FirstError
import MojoSpec.LibraryFunctions
import MojoSpec.Implicit
import MojoSpec.Loops
import MojoSpec.Patterns
import MojoSpec.Writing
import MojoSpec.Texts
import MojoSpec.Validation
import MojoSpec.Views
import MojoSpec.Pointers
import MojoSpec.Elaboration
import MojoSpec.Destruction
import MojoSpec.Execution
import MojoSpec.Soundness
import MojoSpec.Chapters.Gaps
import MojoSpec.Chapters.CompilerBugs
import MojoSpec.Chapters.Validity
import MojoSpec.Chapters.Errors
import MojoSpec.Chapters.Behaviour

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

#doc (Manual) "The Mojo specification" =>

Mojo is a programming language in the Python family for systems and
accelerator programming. This document specifies a subset of Mojo: structs
and their methods, the argument conventions, ownership, moves, copies and
references, the destruction of values, control flow, the number types,
`Bool`, `String`, lists, arrays, tuples and optional values, traits and
generic code, code that runs at compile time, and programs of several
files. It says which programs of the subset are valid, which error an
invalid program reports, and what a valid program does when it runs.

Mojo has no written specification of its own. This specification was
extracted from the open-source Mojo compiler at one version, the reference
version, nightly 1.4.0.dev2026121305, which served as its oracle: it
describes Mojo as that compiler implements it.

The [explorer](explorer/) puts a program beside what the reference version
and this specification each make of it: whether it is valid, which error it
reports if not, and what it prints. Each word of the program links to the
section of this specification that defines it. Its examples are the
programs that this specification is tested against.

The specification is formal. Its definitions are written in Lean 4, and
each section shows each definition as a readable block: what it says, in
words and in mathematical notation, in the style of the WebAssembly
specification. The Lean, with its statements and proofs, is hidden under
each block and opens with a click. The Lean definitions are normative:
where a block and its Lean seem to disagree, the Lean is right.

Readable blocks use the notation of the WebAssembly specification.
$`A ::= B \mid C` gives the alternatives of $`A`, one per row of a grammar
box. $`A^?` is an optional $`A`, and $`A^*` a possibly empty sequence of
$`A`. $`\epsilon` is the empty sequence, and $`|s|` the length of the
sequence $`s`.

The chapters follow the life of a program. Structure gives the syntax of
programs, and numbers what their operations give. Programs of several files says
how their files become one, extensions of a struct what a struct gets beside its own members, and calls
says which parameter gets which argument. Compile-time code says what runs
before the program does, and what is left of it. Types of the library gives the types that are
written in Mojo, and functions of the library the functions. What a program leaves implicit fills in the types and calls that
a program does not write out, and loops and iterators what a `for` goes through. The chapter on writing says how a value becomes text, and the one after it which operations a text has. Validation decides which programs are valid,
and which of its errors of types an invalid one reports. Pointers and origins says until when a
pointer is valid, and the chapter after it where a syntax error stands among these errors. Destruction of values says where a
valid program destroys each value, and execution says what it does when it
runs. Soundness states what validation guarantees about execution.

# The reference version

The reference version is the version of Mojo that this specification
describes.

{includeReadable "." MojoGrimoire.Reference "Versions of Mojo" MojoSpec.Reference (level := 2)}

{include 1 MojoSpec.Structure}

{include 1 MojoSpec.Numbers}

{include 1 MojoSpec.InlineMlir}

{include 1 MojoSpec.Calls}

{include 1 MojoSpec.SeveralFiles}

{include 1 MojoSpec.Extensions}

{include 1 MojoSpec.Comptime}

{include 1 MojoSpec.ComptimeTraits}

{include 1 MojoSpec.Closures}

{include 1 MojoSpec.LibraryTypes}

{include 1 MojoSpec.LibraryFunctions}

{include 1 MojoSpec.Implicit}

{include 1 MojoSpec.Loops}

{include 1 MojoSpec.Patterns}

{include 1 MojoSpec.Writing}

{include 1 MojoSpec.Texts}

{include 1 MojoSpec.Validation}

{include 1 MojoSpec.Views}

{include 1 MojoSpec.Pointers}

{include 1 MojoSpec.FirstError}

{include 1 MojoSpec.Elaboration}

{include 1 MojoSpec.Destruction}

{include 1 MojoSpec.Execution}

{include 1 MojoSpec.Soundness}

# Appendix A: Gaps and divergences
%%%
tag := "gaps-and-divergences"
file := "gaps-and-divergences"
number := false
%%%

This appendix says where the specification and the Mojo compiler at the
reference version part ways. A known gap is a part of Mojo that the
specification does not define yet. A known divergence is a part that it
defines, where it differs from the compiler today: either the compiler has
a bug, and the specification does what the fixed compiler does, or the
specification is wrong, and a tracked issue will bring it in line with the
compiler. Each entry gives an example program.

Outside this appendix and the reference version, the specification does
not speak of the compiler.

{include 2 MojoSpec.Chapters.Gaps}

{include 2 MojoSpec.Chapters.CompilerBugs}

{include 2 MojoSpec.Chapters.Validity}

{include 2 MojoSpec.Chapters.Errors}

{include 2 MojoSpec.Chapters.Behaviour}
