import VersoManual
import MojoGrimoire.Check.ElaborationFoldedPass
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Folded conditions and strict indices on explicit bodies" =>

:::moduleDocs (fingerprint := "621991683570322236")
:::

The rules for folded conditions and for strict indices check the same bodies as ordinary type and ownership validation. Only two flags of the start state differ. Every body check validates the signature and the origin, then runs one core from that start state. So validity of the whole explicit program reduces to one obligation per body core, in each mode that the source selects.

:::readable MojoGrimoire.Check.ValidationPreservation.bodyCore MojoGrimoire.Check.ValidationPreservation.checkBody_core (fingerprint := "16458323174413699991")
*Definition: the body core.* The core of a body runs its block. When the end of the block is reachable, it then reports a missing return for a function with a result, or runs the exit checks. A body check is its signature check, then its origin check, then the core from the start state of its phase and flags.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.CoreKeeps MojoGrimoire.Check.ValidationPreservation.Keeps MojoGrimoire.Check.ValidationPreservation.ResolutionKept (fingerprint := "8593429019210012200")
*Obligations.* A body core is kept when the explicit core accepts, with the same missing return, whenever the source core accepts, from the start state of the given phase and flags. The obligation is stated for every corresponding pair of bodies. Resolution is kept when every resolution before an origin that accepts on the explicit program also accepts on the source.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.SameSig MojoGrimoire.Check.ValidationPreservation.LoweredBody.sig MojoGrimoire.Check.ValidationPreservation.signature_lowered MojoGrimoire.Check.ValidationPreservation.origin_lowered (fingerprint := "2918477480252496186")
A corresponding explicit body keeps the name, parameters, result and origin of its source declaration. Its signature check and its origin check, given the same answer about resolution, are the same as the source's, and so is its start state.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.origin_weaker MojoGrimoire.Check.ValidationPreservation.thunk_weaker (fingerprint := "4997953066001674616")
An accepted origin check stays accepted when fewer declarations are known to resolve before it. When resolution is kept, or not asked for, the explicit body asks no more of resolution than its source.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.body_keeps (fingerprint := "1069785383297204247")
*Theorem.* A body check that accepts on the source accepts on the corresponding explicit body with the same missing return, when its core is kept and resolution is kept or not asked for.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.folded_of_cores (fingerprint := "568636185481087140")
*Theorem.* The rules for folded conditions hold at each explicit body whose source satisfies them, when the type core is kept with the folding flag set. They ask nothing about resolution.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.PhaseResults MojoGrimoire.Check.ValidationPreservation.prefix_checks MojoGrimoire.Check.ValidationPreservation.body_checks MojoGrimoire.Check.ValidationPreservation.phase_bodies MojoGrimoire.Check.ValidationPreservation.type_bodies MojoGrimoire.Check.ValidationPreservation.flow_bodies (fingerprint := "710620518899031958")
Each free function, initializer, method and destructor carries the verdict of a phase, with its missing return, when its core is kept in that phase and resolution is kept. The convention, initializer-shape and method-shape checks that come first are the same on both bodies. This gives the type and ownership obligations of each index mode.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.checkElaborated_of_cores (fingerprint := "6578804172242125811")
*Theorem.* An accepted source program has a valid explicit program when four things hold. The type and ownership cores are kept in each index mode that the source selects. The type core is kept with the folding flag set when the source folds. Resolution is kept. The rules for folded conditions and strict indices then need nothing more, and instantiation needs nothing at all. Each obligation concerns this one accepted source, so its proof may use the acceptance of the whole program.
:::
