import VersoManual
import MojoSpecSite.Appendix

open Verso.Genre Manual

/-!
The divergences of Appendix A in which a program that both the
specification and the compiler accept runs differently
(`docs/decisions/spec.md#appendix-a`). Each entry is an open conformance
gap; the PR that closes it deletes the entry's file.
Each entry is a Markdown file under `MojoSpec/Chapters/Behaviour/`, which
`{appendixEntries}` renders (`MojoSpecSite/Appendix.lean`).
-/

#doc (Manual) "Divergences in what a program does" =>
%%%
tag := "divergences-behaviour"
%%%

In each program below the specification and the compiler accept the
program, and its run differs: mostly in when a value is destroyed, which a
destructor that prints makes visible. In every example, a struct's
`__deinit__` prints `drop`, `del` or `cdel` and the value's number. The
issue that each entry links will bring the specification in line with the
compiler, or, where it awaits a ruling, record that the compiler is wrong.

{appendixEntries}
