import VersoManual
import MojoGrimoire.Parse.TupleMembers
import MojoSpecSite.ReadableElab

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.TupleMembers` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Tuples made of tuples: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.takenReceiver MojoGrimoire.Parse.tupleCall?
*Rule: `reverse` and `concat`.* `t.reverse()` has the elements of $`t` from the last to the
first, and `t.concat(u)` those of $`t` and then those of $`u`. Both take the tuples: one that is named again later is
copied first, `implicitCopy` where it cannot be, and `t^` gives it away. Then each element moves
once, in the order of the result. `reverse` takes no argument and `concat` one tuple. An index in
brackets is one argument too, so `t[]` is an `arityMismatch`.
No function that has a type of its own fits `t^.deinit_with(f)`: it is a `typeMismatch`.
:::

```pins
MojoGrimoire.Parse.takenReceiver 7693691587267870398

MojoGrimoire.Parse.tupleCall? 2374790398623356269
```
