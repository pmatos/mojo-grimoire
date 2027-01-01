import VersoManual
import MojoGrimoire.Interp.Surroundings
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Interp.Surroundings` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The surroundings of a run: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.askSystem MojoGrimoire.Interp.brokenPipeStatus MojoGrimoire.Interp.signalled MojoGrimoire.Interp.onSystem
*Definition: using the surroundings.* An operation on the surroundings updates
them and gives its result, or an error that the evaluation goes on with. At
compile time there are none, and the operation fails. A function
of C also keeps the number of the error as that of its last one. A write to a pipe that nobody can read
ends the program at once, with the status 141, whether the library, a function of C or a system call writes. No `try` and no destructor runs after it, and what C still holds of its
output is lost.
:::

```pins
MojoGrimoire.Interp.askSystem 6513038592813633786

MojoGrimoire.Interp.brokenPipeStatus 11762904551836928519

MojoGrimoire.Interp.onSystem 15876898360049129033

MojoGrimoire.Interp.signalled 13024183336276423141
```
