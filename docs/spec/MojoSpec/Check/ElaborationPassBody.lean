import VersoManual
import MojoGrimoire.Check.ElaborationPassBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Bodies consisting of pass statements" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.passes MojoGrimoire.Check.PassBodyPreservation.check_pass MojoGrimoire.Check.PassBodyPreservation.run_passes MojoGrimoire.Check.PassBodyPreservation.append_blocks
A `pass` leaves control, variables and instantiations alone. A sequence of these statements simply clears temporary information about changes made by the operands of the previous statement. Consecutive blocks have the same effect as their concatenation.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.skipEntry_append_passes
Skipping the entry drop of an `out` result runs through a block of `pass` statements unchanged.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.temp_passes MojoGrimoire.Check.PassBodyPreservation.declared_passes MojoGrimoire.Check.PassBodyPreservation.live_passes MojoGrimoire.Check.PassBodyPreservation.lowered_passes
A sequence of `pass` statements introduces no declarations, reads no variables and needs no temporary cells. The explicit body therefore consists of its parameter destructions followed by exactly those same statements.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.initial MojoGrimoire.Check.PassBodyPreservation.NormalExit MojoGrimoire.Check.PassBodyPreservation.normal_verdict
An ordinary body starts with its parameters in scope and control at entry, and with the structs resolved in declaration order that it is given. If it reaches the end with all ordinary variables in an admissible final state and no instantiations recorded, its result is determined by its signature, its reference origin and whether its result type requires a return.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.pass_normal MojoGrimoire.Check.PassBodyPreservation.explicit_normal MojoGrimoire.Check.PassBodyPreservation.pass_body_eq
For any number of `pass` statements, an ordinary function with a value result has exactly the same type and ownership verdict in the explicit program as in the source program. Owned managed arguments, and the fields of `deinit` arguments whose values are dropped, end before the first statement. Mutable and borrowed arguments survive for the caller. A required return is still reported missing.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.methodSignature_noOrigin
A method's signature with no declared origin is checked the same in the explicit program as in the source program, whatever the test of a `read` parameter used by value, since that test reads only an origin.
:::

```pins
MojoGrimoire.Check.PassBodyPreservation.passes 4211164857251942209

MojoGrimoire.Check.PassBodyPreservation.check_pass 909407633764750839

MojoGrimoire.Check.PassBodyPreservation.run_passes 392545993807085726

MojoGrimoire.Check.PassBodyPreservation.append_blocks 15981760826680974363

MojoGrimoire.Check.PassBodyPreservation.skipEntry_append_passes 13880284040812985411

MojoGrimoire.Check.PassBodyPreservation.temp_passes 9589127669542901379

MojoGrimoire.Check.PassBodyPreservation.declared_passes 6026546828050434127

MojoGrimoire.Check.PassBodyPreservation.live_passes 17936356608501768777

MojoGrimoire.Check.PassBodyPreservation.lowered_passes 11176346298003924584

MojoGrimoire.Check.PassBodyPreservation.initial 783289590438512804

MojoGrimoire.Check.PassBodyPreservation.NormalExit 9127464360915145941

MojoGrimoire.Check.PassBodyPreservation.normal_verdict 14071254288882420974

MojoGrimoire.Check.PassBodyPreservation.pass_normal 7225956621292823661

MojoGrimoire.Check.PassBodyPreservation.explicit_normal 5481556240237304086

MojoGrimoire.Check.PassBodyPreservation.pass_body_eq 12299349515218457568

MojoGrimoire.Check.PassBodyPreservation.methodSignature_noOrigin 576044788427495866
```
