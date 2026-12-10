import VersoManual
import MojoGrimoire.Check.ElaborationDropUnary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Wrapped unary operations" =>

:::moduleDocs
:::

Releases around an operation that is neither a call nor a binary operation run after the operation, those before its call included, and in a quiet state outside instantiation they keep the shape when the places are destructible; a failure of the operation is a failure of the wrapped one. A copy's pre group releases its target in place, so a copy is plain only when that group is empty. Inside, a unary operation's misfit comes from its operand's form, and a wrapped operand is a test by `__bool__` exactly where the operand is one, so the check of the test's result agrees.

:::readable MojoGrimoire.Check.TypeCleanup.cleanup_plain MojoGrimoire.Check.TypeCleanup.follows_wrapped MojoGrimoire.Check.TypeCleanup.tracks_wrapped
The releases around an operation that is neither a call nor a method call run once the operation is checked, before-call ones first, and with none before the operation when that group is empty. Such an operation, when it is not a binary operation either and its pre group is destroyed plainly, with releases follows the source when the unwrapped operation does, whatever it is told about loading late, and its releases are destructible, and it tracks the source when the unwrapped operation does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.rejectAfter_fails MojoGrimoire.Check.TypeCleanup.tracks_rejectMisfit MojoGrimoire.Check.TypeCleanup.follows_folded MojoGrimoire.Check.TypeCleanup.tracks_folded
A rejection after typing always fails, so a rejection by a misfit tracks itself whatever typing precedes it, and so does the rejection of a folded test, in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.boolTest_wraps MojoGrimoire.Check.TypeCleanup.methodUnary_wraps
A wrapping is a test by `__bool__` exactly where the expression it wraps is, so the type of a unary operation on a wrapping is that on the expression, a rejection included.
:::

:::readable MojoGrimoire.Check.TypeCleanup.unary_step
A unary operation, wrapped or not, tracks its source when the induction holds below its measure and the releases of the wrapping are destructible.
:::

```pins
MojoGrimoire.Check.TypeCleanup.cleanup_plain 3508528670892906343

MojoGrimoire.Check.TypeCleanup.follows_wrapped 3528890723178591748

MojoGrimoire.Check.TypeCleanup.tracks_wrapped 18178578012055740366

MojoGrimoire.Check.TypeCleanup.rejectAfter_fails 10045526287957049388

MojoGrimoire.Check.TypeCleanup.tracks_rejectMisfit 2091141095651123515

MojoGrimoire.Check.TypeCleanup.follows_folded 6173387828679819631

MojoGrimoire.Check.TypeCleanup.tracks_folded 9529768073614206209

MojoGrimoire.Check.TypeCleanup.boolTest_wraps 8794555232901516108

MojoGrimoire.Check.TypeCleanup.methodUnary_wraps 7853023310920646647

MojoGrimoire.Check.TypeCleanup.unary_step 5991620944630802597
```
