import VersoManual
import MojoSpecSite.Appendix

open Verso.Genre Manual

/-!
The known gaps of Appendix A: the parts of Mojo that the specification does
not define yet (`docs/decisions/spec.md#appendix-a`). A PR that covers a gap
deletes its entry's file; a PR that finds one adds one.
Each entry is a Markdown file under `MojoSpec/Chapters/Gaps/`, which
`{appendixEntries}` renders (`MojoSpecSite/Appendix.lean`).
-/

#doc (Manual) "Known gaps" =>
%%%
tag := "known-gaps"
%%%

A known gap is a part of Mojo that this specification does not define yet.
Mojo programs that use one are outside the subset that the specification
covers. Some of them the specification marks as outside the subset (the
section "What the subset leaves out"); others it rejects with an error
class, although the compiler accepts them. Each gap below is tracked by an
issue of mojo-grimoire, which the entry links.

{appendixEntries}
