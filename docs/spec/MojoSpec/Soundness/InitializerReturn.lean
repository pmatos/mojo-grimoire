import VersoManual
import MojoGrimoire.Soundness.InitializerReturn
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The lifetime of a replaced receiver" =>

:::moduleDocs
:::

An initializer can return a value even after it has started filling fields. Each path reaching the replacement must leave the previous receiver empty or whole.

:::readable MojoGrimoire.Soundness.ReplacementValue MojoGrimoire.Soundness.ValidInitializer.replace
Assume that validating the expression against the receiver type justifies evaluating it at smaller fuel. With ordinary calls and recursive constructions safe at smaller fuel, evaluation supplies a whole value and may change ordinary scalar parameters. An expression reading the receiver runs before the old value is cleared. Other expressions run afterwards. The rule for ending the receiver’s lifetime justifies clearing it in both cases. The return leaves a whole receiver. No later statement in the block can change it, and validation of the remaining statements preserves unreachability.
:::

:::readable MojoGrimoire.Soundness.copyVarReads MojoGrimoire.Soundness.ReceiverFrame.copyReplacement
At a reachable copy, the variable being copied must already be initialized. A return of a copy of `self` can therefore read a whole receiver. A return of a copy of a borrowed parameter can still read the entire parameter after the receiver is cleared, even when the parameter refers to a field of a larger value.
:::

```pins
MojoGrimoire.Soundness.ReplacementValue 2178027295593793167

MojoGrimoire.Soundness.ValidInitializer.replace 11134380699328498000

MojoGrimoire.Soundness.copyVarReads 6985711691833826158

MojoGrimoire.Soundness.ReceiverFrame.copyReplacement 6389790278847321681
```
