import VersoManual
import MojoSpecSite.Appendix

open Verso.Genre Manual

/-!
The divergences of Appendix A where the compiler has a bug: one entry per
decision-log entry that is not a pin and is not resolved or withdrawn
(`docs/conformance/decision-log.md`, `docs/decisions/spec.md#appendix-a`).
Each entry is a Markdown file under `MojoSpec/Chapters/CompilerBugs/`, which
`{appendixEntries}` renders (`MojoSpecSite/Appendix.lean`).
-/

#doc (Manual) "Divergences where the compiler has a bug" =>
%%%
tag := "compiler-bugs"
%%%

In each program below the compiler at the reference version has a bug,
and the specification says what the fixed compiler does. Each entry names
its entry in mojo-grimoire's decision log, which gives the evidence. A
ruling marked provisional may change once it has been discussed with
Modular.

{appendixEntries}
