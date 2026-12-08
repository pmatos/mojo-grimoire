import VersoManual
import MojoGrimoire.Check.ElaborationPassBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Bodies consisting of pass statements" =>

:::moduleDocs (fingerprint := "17983494126525523238")
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.passes MojoGrimoire.Check.PassBodyPreservation.check_pass MojoGrimoire.Check.PassBodyPreservation.run_passes MojoGrimoire.Check.PassBodyPreservation.append_blocks (fingerprint := "10092308427284491597")
A `pass` leaves control, variables and instantiations alone. A sequence of these statements simply clears temporary information about changes made by the operands of the previous statement. Consecutive blocks have the same effect as their concatenation.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.skipEntry_append_passes (fingerprint := "13880284040812985411")
Skipping the entry drop of an `out` result runs through a block of `pass` statements unchanged.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.temp_passes MojoGrimoire.Check.PassBodyPreservation.declared_passes MojoGrimoire.Check.PassBodyPreservation.live_passes MojoGrimoire.Check.PassBodyPreservation.lowered_passes (fingerprint := "12125019572542806434")
A sequence of `pass` statements introduces no declarations, reads no variables and needs no temporary cells. The explicit body therefore consists of its parameter destructions followed by exactly those same statements.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.initial MojoGrimoire.Check.PassBodyPreservation.NormalExit MojoGrimoire.Check.PassBodyPreservation.normal_verdict (fingerprint := "15198473115332187170")
An ordinary body starts with its parameters in scope and control at entry. If it reaches the end with all ordinary variables in an admissible final state and no instantiations recorded, its result is determined by its signature, its reference origin and whether its result type requires a return.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.pass_normal MojoGrimoire.Check.PassBodyPreservation.explicit_normal MojoGrimoire.Check.PassBodyPreservation.pass_body_eq (fingerprint := "1762119695489365196")
For any number of `pass` statements, an ordinary function with a value result has exactly the same type and ownership verdict in the explicit program as in the source program. Owned managed arguments end before the first statement. Mutable and borrowed arguments survive for the caller. A required return is still reported missing.
:::
