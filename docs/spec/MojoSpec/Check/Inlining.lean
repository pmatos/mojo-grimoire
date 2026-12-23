import VersoManual
import MojoGrimoire.Check.Inlining
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Inlining`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Inlined and exported functions: readable blocks" =>

:::moduleDocs
:::

The body of a function that is always inlined stands where the function is
called. When such functions call each other in a circle this has no end. An
exported function has a symbol of its own, so it is instantiated though nothing
calls it.

:::readable MojoGrimoire.Check.InstBodies MojoGrimoire.Check.placeDecorators
*Definition: the decorators of a body.* The initializers of a struct are numbered
in the order written, and the last has the place `S.__init__`. Every other body
has the decorators of its declaration.
:::

:::readable MojoGrimoire.Check.circling MojoGrimoire.Check.checkInlining
*Rule: recursion of inlined functions.* Take the instantiated functions that are
always inlined, and leave out, again and again, each that calls none of those
left. The program is rejected when one stays (`inlinedRecursion`): it calls itself through functions
that are all always inlined. Only calls in reachable statements count. A
function on the circle that is not always inlined breaks it.
:::

:::readable MojoGrimoire.Check.exports MojoGrimoire.Check.checkExports
*Rule: exported functions.* The symbol of an exported function or method is the
string that `@export` gives, or its own name. No two have the same symbol, and
none but $`\mathsf{main}` has the symbol `main` (`duplicate`).
:::

```pins

MojoGrimoire.Check.InstBodies 2871116779886665167

MojoGrimoire.Check.placeDecorators 16122152490570247515

MojoGrimoire.Check.circling 10214900410753059787

MojoGrimoire.Check.checkInlining 17651108612362679847

MojoGrimoire.Check.exports 14162070241211387621

MojoGrimoire.Check.checkExports 15843760464186404717
```
