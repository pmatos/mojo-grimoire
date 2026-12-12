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
A body starts with its parameters in scope, control at entry and the structs resolved in declaration order that it is given. The entry records account for whether an initializer has any fields to fill. If it holds no `break` or `continue` outside a loop, reaches the end with all ordinary variables in an admissible final state and no instantiations recorded, its result is determined by its signature, its reference origin and whether it must return a value or a reference.
:::

:::readable MojoGrimoire.Check.PassBodyPreservation.quiet_pass_list MojoGrimoire.Check.PassBodyPreservation.quiet_drops MojoGrimoire.Check.PassBodyPreservation.mem_skipEntry MojoGrimoire.Check.PassBodyPreservation.quiet_elabBody_nil MojoGrimoire.Check.PassBodyPreservation.quiet_empty MojoGrimoire.Check.PassBodyPreservation.quiet_passes
`pass` statements and drops hold no `break`, `continue` or `return`. The explicit body of a function whose body is empty only destroys values. A body of `pass` statements and its explicit body therefore hold no `break`, `continue` or `return`.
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

MojoGrimoire.Check.PassBodyPreservation.run_passes 14066022944564491358

MojoGrimoire.Check.PassBodyPreservation.append_blocks 15981760826680974363

MojoGrimoire.Check.PassBodyPreservation.skipEntry_append_passes 13880284040812985411

MojoGrimoire.Check.PassBodyPreservation.temp_passes 9589127669542901379

MojoGrimoire.Check.PassBodyPreservation.declared_passes 6026546828050434127

MojoGrimoire.Check.PassBodyPreservation.live_passes 17936356608501768777

MojoGrimoire.Check.PassBodyPreservation.lowered_passes 11176346298003924584

MojoGrimoire.Check.PassBodyPreservation.initial 7367034933897266504

MojoGrimoire.Check.PassBodyPreservation.NormalExit 9127464360915145941

MojoGrimoire.Check.PassBodyPreservation.normal_verdict 13083528827052016070

MojoGrimoire.Check.PassBodyPreservation.pass_normal 12890755735119932889

MojoGrimoire.Check.PassBodyPreservation.explicit_normal 14523517307611816401

MojoGrimoire.Check.PassBodyPreservation.pass_body_eq 12299349515218457568

MojoGrimoire.Check.PassBodyPreservation.methodSignature_noOrigin 576044788427495866

MojoGrimoire.Check.PassBodyPreservation.quiet_pass_list 1462548905978427842

MojoGrimoire.Check.PassBodyPreservation.quiet_drops 9548716259332236056

MojoGrimoire.Check.PassBodyPreservation.mem_skipEntry 17695059085342823305

MojoGrimoire.Check.PassBodyPreservation.quiet_elabBody_nil 766885501007933392

MojoGrimoire.Check.PassBodyPreservation.quiet_empty 10114096653817074545

MojoGrimoire.Check.PassBodyPreservation.quiet_passes 15244855652474350484
```
