# State soundness at the interpreter entry

Status: accepted
Tier: direction; area: semantics

## Decision

Phase 2 states soundness at the entry point of the executable interpreter.
For every program in the proved fragment that `Check.checkProgram` accepts
and every amount of fuel, `Interp.runMain` on `Elab.elabProgram` of that
program must finish or report `outOfFuel` or `indexOutOfBounds`. The run
uses the driver's default depth bound. The output printed before an error
is unrestricted. Every `stuck` result is forbidden, whatever its message.

`Soundness.SoundOn` states this proposition for a given fragment. Each
fragment restricts the syntax. `Soundness.SoundOnSource` states it for the
source programs of a fragment, and `SourceSoundness` is the obligation for
the whole language. `soundOnSource_iff` proves the source form equivalent
to `SoundOn` of the source programs in the fragment. Gate G2 requires it for every accepted
source program after one elaboration. The companion property, that the
checker accepts the resulting elaborated code directly, including its
inserted ownership operations, is tested rather than proved
(ADR-2026-12-07-0953). Both use the same source domain. Elaboration-only syntax
and hidden temporary names belong to the elaborated domain. The human
agreed the sequence in epic #30 on November 16, 2026 and ruled on the
source domain on December 3 (#459). Malformed declaration and member
order metadata uses the complete default order (#458).

## Why

Running the actual elaborated code includes ownership operations inserted
by the elaborator. In particular, reading a moved value or destroying it
a second time ends the run with `stuck`. Ill-typed operations also end
with `stuck`. Quantifying over fuel covers programs with arbitrarily long
or nonterminating loops. Exhaustion of fuel or depth is part of the
definition of bounded execution. An out-of-bounds index can arise with
correct operand types and ownership.

## Rejected alternatives

A theorem about a separate evaluator would require a further proof that
its results agree with the executable. Requiring every accepted program
to finish would rule out divergent programs and valid programs that
encounter an index error. Checking a finite set of fuel settings would
leave other executions outside the theorem.
