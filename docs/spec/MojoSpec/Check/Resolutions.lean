import VersoManual
import MojoGrimoire.Check.Resolutions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Resolutions`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What callees resolve to: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.Resolutions MojoGrimoire.Check.failure? MojoGrimoire.Check.outcome
*Definition: what callees resolve to.* The program alone fixes whether a
callee resolves, and with which error it fails if it does not. So the answer
for each function and each method of the program is the same at every use. The
answers are kept with the structs that the declarations resolve in their
order. A callee with no answer among them is resolved at its use.
:::

:::readable MojoGrimoire.Check.outcome_failure?
*Theorem: an answer stands for its resolution.* The resolution that an answer
stands for is the one that gave the answer.
:::

```pins
MojoGrimoire.Check.Resolutions 6226283096171922165

MojoGrimoire.Check.failure? 5563877575665697375

MojoGrimoire.Check.outcome 17203106016049282426

MojoGrimoire.Check.outcome_failure? 1321880551369359662
```
