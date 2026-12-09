import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Reference
import MojoSpec.Structure
import MojoSpec.Implicit
import MojoSpec.Validation
import MojoSpec.ValidationCases
import MojoSpec.Elaboration
import MojoSpec.Destruction
import MojoSpec.Execution
import MojoSpec.Soundness
import MojoSpec.SoundnessScalar
import MojoSpec.SoundnessLists
import MojoSpec.SoundnessStructs
import MojoSpec.SoundnessDestruction
import MojoSpec.SoundnessReferences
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
references, the destruction of values, control flow, `Int`, `Bool`, lists
and arrays. It says which programs of the subset are valid, which error an
invalid program reports, and what a valid program does when it runs.

Mojo has no written specification of its own. This specification was
extracted from the open-source Mojo compiler at one version, the reference
version, nightly 1.3.0.dev2026111905, which served as its oracle: it
describes Mojo as that compiler implements it.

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
programs. What a program leaves implicit fills in the types and calls that
a program does not write out. Validation decides which programs are valid,
and which error an invalid one reports. Destruction of values says where a
valid program destroys each value, and execution says what it does when it
runs. Soundness states what validation guarantees about execution.

# The reference version

The reference version is the version of Mojo that this specification
describes.

{includeReadable "." MojoGrimoire.Reference "Versions of Mojo" MojoSpec.Reference (level := 2)}

{include 1 MojoSpec.Structure}

{include 1 MojoSpec.Implicit}

{include 1 MojoSpec.Validation}

{include 1 MojoSpec.ValidationCases}

{include 1 MojoSpec.Elaboration}

{include 1 MojoSpec.Destruction}

{include 1 MojoSpec.Execution}

{include 1 MojoSpec.Soundness}

{include 1 MojoSpec.SoundnessScalar}

{include 1 MojoSpec.SoundnessLists}

{include 1 MojoSpec.SoundnessStructs}

{include 1 MojoSpec.SoundnessDestruction}

{include 1 MojoSpec.SoundnessReferences}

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
