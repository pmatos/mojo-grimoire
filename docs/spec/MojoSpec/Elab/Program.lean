import VersoManual
import MojoGrimoire.Elab.Program
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Program`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Programs made explicit: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.elabMoved
*Definition: a function made explicit.* A function, a method or an
initializer is made explicit as *Points of destruction* says, then each
copy whose source dies as it is made becomes a move, as *Moves at a last
use* says, but for the places that generic code copies (`Program.copied`).
A `deinit` parameter that a `finally` fills dies as a `var` parameter does (`settledParam`).
:::

:::readable MojoGrimoire.Elab.elabDeinit
*Definition: destructors.* In `__deinit__(deinit self)` the fields of
`self` are slots of their own. Those whose values are dropped are owned on
entry. Fields that die at one operation die in the order it reads them.
For example, in `self.b.r = pick(self.b.r, self.a)`, if both old values
die at the call, the old `self.b.r` dies first. Fields the body never
uses die in declaration order before the body runs. A part inside a
field that the body assigns, `self.a.x`, is a slot below the field's:
its old value dies at its own last use, before the body runs when the
body replaces it before any use; only the parts of `self` can die before
the body runs, as a local variable does not exist yet. The body's
elements of an `Int` read late are marked, and its temporaries named, as
in a function.
:::

:::readable MojoGrimoire.Elab.elabStruct MojoGrimoire.Elab.elabProgram
*Definition: programs.* A program is made explicit function by function:
every function, initializer, method and destructor, each function's last
copies into owning destinations made moves (`elabMoved`). Each function sees which parameters of the others borrow their argument (`withLent`). The initializers that a struct declares before its last are among its methods, under names of their own (`renameInits`).
:::

```pins
MojoGrimoire.Elab.elabDeinit 3875760379403150140

MojoGrimoire.Elab.elabMoved 5404691536350393734

MojoGrimoire.Elab.elabStruct 10667988532255845691

MojoGrimoire.Elab.elabProgram 7863939004130756597
```
