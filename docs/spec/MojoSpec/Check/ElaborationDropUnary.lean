import VersoManual
import MojoGrimoire.Check.ElaborationDropUnary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Wrapped unary operations" =>

:::moduleDocs
:::

A failed operation still fails when wrapped in releases. In a quiet
state outside instantiation, releasing destructible places preserves
the shape of the state. A copy can release its target in place before
it runs, so a copy is plain only when its pre group is empty. A unary
operation's misfit depends on its operand's form. A wrapper preserves
whether an operand is a test by `__bool__`, so the test has the same
result with or without the wrapper.

:::readable MojoGrimoire.Check.TypeCleanup.cleanup_plain MojoGrimoire.Check.TypeCleanup.follows_wrapped MojoGrimoire.Check.TypeCleanup.tracks_wrapped
For an operation other than a call, the pre group of releases runs
first. A retained literal carries its releases to the load of that
operand. Other operations run their releases once checked.

Suppose the operation is also outside the binary case, its releases
are legal and its pre group is destroyed plainly. If the operation
follows the source whether loaded immediately or later, the wrapped
operation follows it too. The same holds for tracking failures.
:::

:::readable MojoGrimoire.Check.TypeCleanup.rejectAfter_fails MojoGrimoire.Check.TypeCleanup.tracks_rejectMisfit MojoGrimoire.Check.TypeCleanup.follows_folded MojoGrimoire.Check.TypeCleanup.tracks_folded
A rejection after typing always fails, so a rejection by a misfit tracks itself whatever typing precedes it, and so does the rejection of a folded test, in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.methodUnary_wraps
The type of a unary operation on a wrapping is that on the expression it wraps, a rejection included.
:::

:::readable MojoGrimoire.Check.TypeCleanup.unary_step
A unary operation, wrapped or not, tracks its source when the induction holds below its measure and the releases of the wrapping are destructible.
:::

```pins
MojoGrimoire.Check.TypeCleanup.cleanup_plain 2758218166825018955

MojoGrimoire.Check.TypeCleanup.follows_wrapped 3528890723178591748

MojoGrimoire.Check.TypeCleanup.tracks_wrapped 18178578012055740366

MojoGrimoire.Check.TypeCleanup.rejectAfter_fails 10045526287957049388

MojoGrimoire.Check.TypeCleanup.tracks_rejectMisfit 2091141095651123515

MojoGrimoire.Check.TypeCleanup.follows_folded 6173387828679819631

MojoGrimoire.Check.TypeCleanup.tracks_folded 9529768073614206209

MojoGrimoire.Check.TypeCleanup.methodUnary_wraps 7853023310920646647

MojoGrimoire.Check.TypeCleanup.unary_step 5991620944630802597
```
