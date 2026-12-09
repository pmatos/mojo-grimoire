import VersoManual
import MojoSpecSite.Appendix

open Verso.Genre Manual

/-!
The divergences of Appendix A in which the specification and the compiler
both reject a program, with different errors
(`docs/decisions/spec.md#appendix-a`). Each entry is an open conformance
gap; the PR that closes it deletes the entry's file.
Each entry is a Markdown file under `MojoSpec/Chapters/Errors/`, which
`{appendixEntries}` renders (`MojoSpecSite/Appendix.lean`).
-/

#doc (Manual) "Divergences in which error a program reports" =>
%%%
tag := "divergences-errors"
%%%

In each program below the specification and the compiler both reject the
program, but the specification reports another class of error. Sometimes
both find the same errors and report a different one first. The issue
that each entry links will bring the specification in line with the
compiler.

{appendixEntries}
