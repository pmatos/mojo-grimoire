import VersoManual
import MojoGrimoire.Check.ElaborationFunctionExit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters at the end of an empty body" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.owned_drops MojoGrimoire.Check.FunctionExitPreservation.entry_accepts
The slots that a function owns on entry are its owned and mutable parameters whose type requires destruction, and the fields of each `deinit` parameter whose values do. From the initial state of distinct parameters, at declarations that give each struct of the program the same fields, the destructions of any selection of them succeed in the order of the slots and keep reachability and the recorded instantiations; when the selection holds no mutable parameter, every variable that may end is left in a state in which it still may. Entry liveness selects such a set for any body, and the local declarations add no destruction of a selected slot, so checking the destruction preamble succeeds in the actual initial parameter state for any body, independently of whether that body later checks.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.empty_body MojoGrimoire.Check.FunctionExitPreservation.entry_run
An empty body without an `out` result is made explicit as the destruction of the slots the function owns, but those of its mutable parameters: its owned parameters whose type requires destruction, and the fields of each `deinit` parameter whose values do. From the initial state of distinct parameters, at declarations that give each struct of the program the same fields, all of these destructions succeed in order, keep reachability and the recorded instantiations, and leave every variable that may end in a state in which it still may.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.param_complete MojoGrimoire.Check.FunctionExitPreservation.empty_body_exit MojoGrimoire.Check.FunctionExitPreservation.elabFun_empty_accepts
In an empty ordinary function the caller still needs each mutable argument. After all the destructions of its entry, reachability and instantiation events agree with entry, and the complete function exit is valid. For every valid signature without an `out` result, block validation accepts the complete explicit block in the type and flow passes, with arbitrary parameter count and types. The enclosing function check still reports a missing return if the signature requires a result.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.checked_empty
Against declarations that give each struct of the program the same fields, making parameter lifetimes explicit in an empty body gives exactly the original result. This includes a signature or reference-origin error, a missing return and the event sequence. The rule covers every ordinary parameter convention, both index policies, the folded-condition mode and both the type and ownership phases.
:::

```pins
MojoGrimoire.Check.FunctionExitPreservation.param_complete 4067025977514887874

MojoGrimoire.Check.FunctionExitPreservation.empty_body_exit 10869474394917932376

MojoGrimoire.Check.FunctionExitPreservation.checked_empty 12887246454813065028

MojoGrimoire.Check.FunctionExitPreservation.empty_body 10347650755927931803

MojoGrimoire.Check.FunctionExitPreservation.entry_run 3489521022038214524

MojoGrimoire.Check.FunctionExitPreservation.elabFun_empty_accepts 8426895486652649581

MojoGrimoire.Check.FunctionExitPreservation.owned_drops 11891146089787052825

MojoGrimoire.Check.FunctionExitPreservation.entry_accepts 5411301961508262733
```
