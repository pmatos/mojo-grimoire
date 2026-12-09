import VersoManual
import MojoSpecSite.Appendix

open Verso.Genre Manual

/-!
The divergences of Appendix A in which the specification and the compiler
disagree on whether a program is valid
(`docs/decisions/spec.md#appendix-a`). Each entry is an open conformance
gap; the PR that closes it deletes the entry's file.
Each entry is a Markdown file under `MojoSpec/Chapters/Validity/`, which
`{appendixEntries}` renders (`MojoSpecSite/Appendix.lean`).
-/

#doc (Manual) "Divergences in which programs are valid" =>
%%%
tag := "divergences-validity"
%%%

In each program below the specification is wrong: it accepts a program
that the compiler rejects, or rejects one that the compiler accepts. The
issue that each entry links will bring the specification in line with the
compiler. Some wait for a ruling, which the entry says.

{appendixEntries}
