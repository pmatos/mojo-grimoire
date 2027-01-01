import VersoManual
import MojoGrimoire.Check.Phase
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Phase`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The phases of validation: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.Phase MojoGrimoire.Check.Stage MojoGrimoire.Check.InstEvent MojoGrimoire.Check.Waiting
*Definition: phases and stages.* Validation goes through a program three
times: for its names and types, for the flow of its values, and for the
functions that it instantiates. The first phase that finds an error gives
the program's error. The flow phase has three stages: the uses of values, then
the values that may not end, and then the values that must be destroyed by a
call and are not. The instantiation phase records the calls
of a body, and the errors that count as a call does, in their order. A call of
a C function is recorded with the kinds of what it passes and takes. So is
each write of a text to a writer, and each write to a file descriptor by the writer of a struct. A late
getter that waits for its operation keeps the places that it changes, and those
that its arguments move (`Waiting`).
:::

```pins
MojoGrimoire.Check.Phase 14542947424897948214

MojoGrimoire.Check.Stage 17222634248423028435

MojoGrimoire.Check.InstEvent 9629691586274065620

MojoGrimoire.Check.Waiting 2361729315993569668
```
