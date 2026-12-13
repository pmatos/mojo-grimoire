import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.Statement

open Verso.Genre Manual
open MojoSpecSite

/-!
The chapter on soundness: its statement. The proofs of the statement for
fragments of the language are outside the spec while the model is
completed (ADR-2026-12-13-1321).
-/

#doc (Manual) "Soundness" =>

Soundness states what validation guarantees about execution: a run of a
valid program never gets stuck. It ends, runs out of steps, or stops with
one of the errors that execution defines. The statement is made for one
fragment of the language at a time.

{includeReadable "." MojoGrimoire.Soundness.Statement "The statement" MojoSpec.Soundness.Statement (level := 1)}
