import VersoManual
import MojoGrimoire.Check.ElaborationFoldedPass
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Folded conditions and strict indices on explicit bodies" =>

:::moduleDocs
:::

Every body check validates the signature and the origin, then runs one core from a start state of its phase and flags and of the structs that the declarations resolve in their order. Type and ownership validation run it after the convention and shape checks, with an owner for free functions and methods. The rules for folded conditions run the bare body check with the folding flag set and no owner. The rules for strict indices rerun type and ownership validation with the strict flag set. So validity of the whole explicit program reduces to one obligation per body core and mode, together with one fact about resolution.

:::readable MojoGrimoire.Check.ValidationPreservation.bodyCore MojoGrimoire.Check.ValidationPreservation.checkBody_core
*Definition: the body core.* The core of a body runs its block. It then reports a `break` or `continue` that stands outside any loop and can be reached. Otherwise, when the end of the block is reachable, it then reports a missing return for a function with a result type other than `None` or a reference result, or runs the exit checks. A body check is its signature check, then its origin check, then the core from the start state of its phase, its flags and the structs that the declarations resolve in their order.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Carried MojoGrimoire.Check.ValidationPreservation.Carried.accepts MojoGrimoire.Check.ValidationPreservation.Carried.checks MojoGrimoire.Check.ValidationPreservation.prefix_carried
*Definition: a carried verdict.* One result carries another when it accepts whenever the other accepts. When the flag `exact` is set, it also keeps the same missing return. Only type validation reads the missing return. A carried verdict stays carried behind a common check that runs first.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.CoreKeeps MojoGrimoire.Check.ValidationPreservation.Keeps MojoGrimoire.Check.ValidationPreservation.ResolutionKept
*Obligations.* A body core is kept when the explicit core carries the source core from each body's start state of the given phase and flags, with the structs that the source's declarations resolve in their order. The obligation is stated for every corresponding pair of bodies. Resolution is kept when every resolution before an origin that accepts on the explicit program also accepts on the source.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.SameSig MojoGrimoire.Check.ValidationPreservation.LoweredBody.sig MojoGrimoire.Check.ValidationPreservation.signature_lowered MojoGrimoire.Check.ValidationPreservation.origin_lowered (pin := MojoGrimoire.Check.PassBodyPreservation.initial)
A corresponding explicit body keeps the name, parameters, result and origin of its source declaration. Its signature check is the same as the source's. Its origin check is the same, given the same answer about resolution. The start state also depends on the phase and flags, which structs have no fields and the structs resolved in declaration order. Making ownership explicit preserves both struct properties, so corresponding bodies start in the same state at the same phase and flags.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.origin_weaker MojoGrimoire.Check.ValidationPreservation.originNames_weaker MojoGrimoire.Check.ValidationPreservation.thunk_weaker
An accepted origin check, or check of an origin's names, stays accepted when its resolution test holds less often. When resolution is kept, or not asked for, the explicit body's test holds only where its source's does.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.registerOrigins_weaker
Turning off the check of register-passable origins cannot reject a signature
accepted with the check on.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.body_keeps
*Theorem.* A body check on the corresponding explicit body carries the source's whenever its core is kept, provided resolution is kept or not asked for. The missing return is kept when the core keeps it.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.phase_bodies
Each free function, initializer, method and destructor carries the verdict of a phase when its core is kept in that phase and resolution is kept. The convention, initializer-shape and method-shape checks that come first are the same on both bodies. Any relation that a carried verdict implies then holds at every declaration.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.checkElaborated_of_cores
*Theorem.* An accepted source program has a valid explicit program when four things hold. The type cores are kept with their missing returns, and the ownership cores are kept, in each index mode that the source selects. The type cores are kept with the folding flag set when the source folds. Resolution is kept. The rules for folded conditions ask nothing about resolution, and instantiation needs nothing at all. Each obligation concerns this one accepted source, so its proof may use the acceptance of the whole program.
:::

```pins
MojoGrimoire.Check.ValidationPreservation.registerOrigins_weaker 6748645699365894041

MojoGrimoire.Check.ValidationPreservation.bodyCore 9813734779521511527

MojoGrimoire.Check.ValidationPreservation.checkBody_core 101274328872174680

MojoGrimoire.Check.ValidationPreservation.Carried 11130194943625733007

MojoGrimoire.Check.ValidationPreservation.Carried.accepts 3594408959560202449

MojoGrimoire.Check.ValidationPreservation.Carried.checks 11762190974392285404

MojoGrimoire.Check.ValidationPreservation.prefix_carried 16155077001177027442

MojoGrimoire.Check.ValidationPreservation.CoreKeeps 17204940496988715519

MojoGrimoire.Check.ValidationPreservation.Keeps 8053334671555611905

MojoGrimoire.Check.ValidationPreservation.ResolutionKept 14447580042320642878

MojoGrimoire.Check.ValidationPreservation.SameSig 14077035044180433987

MojoGrimoire.Check.ValidationPreservation.LoweredBody.sig 7667482151615658395

MojoGrimoire.Check.ValidationPreservation.signature_lowered 11655747183293494293

MojoGrimoire.Check.ValidationPreservation.origin_lowered 1459764545644202688

MojoGrimoire.Check.PassBodyPreservation.initial 7367034933897266504

MojoGrimoire.Check.ValidationPreservation.origin_weaker 17599726549265588727

MojoGrimoire.Check.ValidationPreservation.thunk_weaker 12456772177731268744

MojoGrimoire.Check.ValidationPreservation.body_keeps 9260457219562206455

MojoGrimoire.Check.ValidationPreservation.phase_bodies 4121429534110704973

MojoGrimoire.Check.ValidationPreservation.checkElaborated_of_cores 10608101715848775625

MojoGrimoire.Check.ValidationPreservation.originNames_weaker 15780739775418082144
```
