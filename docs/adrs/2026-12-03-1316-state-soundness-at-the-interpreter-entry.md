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
fragment is specified by its syntax. Increasing the fragment preserves
the statement. Gate G2 requires a proof for every accepted program. The
human agreed this sequence in epic #30 on November 16, 2026.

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
