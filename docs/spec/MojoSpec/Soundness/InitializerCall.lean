import VersoManual
import MojoGrimoire.Soundness.InitializerCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Construction by an explicit initializer" =>

:::moduleDocs
:::

An explicit initializer gets its own fresh receiver before its arguments are evaluated. A construction used as a value reads that receiver twice. The return from the initializer reads it first. After the temporaries of the arguments die, the construction reads it again.

:::readable MojoGrimoire.Soundness.noValueReturn MojoGrimoire.Soundness.initBody_of_noValueReturn MojoGrimoire.Soundness.initReturns_of_noValueReturn
When no return carries an expression, even inside a branch or loop, the initializer runs its body unchanged. Bare returns can still end the body early.
:::

:::readable MojoGrimoire.Soundness.madeBy_receiver
The receiver occupies the first argument position and contributes no temporary. Each argument temporary therefore has its position increased by one.
:::

:::readable MojoGrimoire.Soundness.SafeInitializerBody
*Definition of a safe initializer body.* At each smaller fuel, the receiver starts in a separate cell with its root pending. The other parameters hold whole values. On successful exit from the body, including a return that supplies a value for the receiver, every part of the receiver is initialized. Apart from filling that cell, the body may allocate cells and change scalar parameters. Owned parameters can be cleared as they die. Borrowed parameters must still hold whole values.
:::

:::readable MojoGrimoire.Soundness.readReceiver MojoGrimoire.Soundness.callInitializer
Reading the completed receiver at function return changes no cell. Filling it changes no cell of the caller. A struct held in an argument temporary remains intact until cleanup begins. When cleanup preserves the receiver and changes only permitted cells, the receiver remains whole.
:::

:::readable MojoGrimoire.Soundness.evalInitializer (pin := MojoGrimoire.Soundness.NoDeinit)
In an accepted program with no destructors, take a construction used as a value with no inserted drops at the call. Assume the caller's frame holds, calls and the initializer body are safe at smaller fuel, and the arguments meet the rules for scalar and borrowed struct parameters. The caller may itself be constructing a receiver. The argument temporaries lie beyond the fresh receiver. Destroying them leaves the receiver intact for the second read. A successful construction gives a whole value of the declared struct type. Only scalar cells of the caller's variables can change among the original cells.
:::

```pins
MojoGrimoire.Soundness.noValueReturn 9188332528663176136

MojoGrimoire.Soundness.initBody_of_noValueReturn 14946397725061338197

MojoGrimoire.Soundness.initReturns_of_noValueReturn 16671362405578247941

MojoGrimoire.Soundness.madeBy_receiver 3991590995819912407

MojoGrimoire.Soundness.SafeInitializerBody 17682183777163728095

MojoGrimoire.Soundness.readReceiver 1544720177383877333

MojoGrimoire.Soundness.callInitializer 8899530239008053285

MojoGrimoire.Soundness.evalInitializer 16362298800033260337

MojoGrimoire.Soundness.NoDeinit 10657658016755602137
```
