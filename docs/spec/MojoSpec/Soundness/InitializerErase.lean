import VersoManual
import MojoGrimoire.Soundness.InitializerErase
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating an expression without the receiver" =>

:::moduleDocs
:::

An initializer can compute a field from an expression such as `x + bump(x)`, where `bump` takes `x` by `mut`. Removing the binding of `self` leaves the call, its effects and the value read from `x` after the call unchanged. The receiver's cell stays in the store.

:::readable MojoGrimoire.Soundness.ReceiverFree MojoGrimoire.Soundness.ReceiverFree.scalar
The expressions covered here are scalar expressions built from integer and Boolean literals, variables other than `self`, unary and binary operators, and calls of ordinary functions with scalar parameters. The function name cannot be `self`. The same rules apply inside each argument.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.Same MojoGrimoire.Soundness.ReceiverFree.Same.bindEq MojoGrimoire.Soundness.ReceiverFree.Same.bind MojoGrimoire.Soundness.ReceiverFree.Same.nested
Two evaluations agree when they give the same outcome and leave the same machine from every starting machine. A restriction on the possible results of a successful evaluation lets the next step consider only those results. This reasoning also applies when evaluation takes stack levels.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.Same.any MojoGrimoire.Soundness.ReceiverFree.Same.pure MojoGrimoire.Soundness.ReceiverFree.Same.out
The restriction may allow any result. An immediate value must satisfy it. Exhausting the fuel gives no successful result.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.Simple MojoGrimoire.Soundness.ReceiverFree.Ready MojoGrimoire.Soundness.ReceiverFree.Simple.load MojoGrimoire.Soundness.ReceiverFree.Ready.load
A delayed operand is already a value or a location. An argument is ready to pass, or waits for a read or a copy of such an operand. None of these reads looks up a name.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.loopEq MojoGrimoire.Soundness.ReceiverFree.loadsEq
Agreement at each step gives agreement over all passes of a loop. Thus the reads agree even when copies must run before the other reads.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.emptyDrops MojoGrimoire.Soundness.ReceiverFree.dropsEq MojoGrimoire.Soundness.ReceiverFree.cleanup
Releasing an empty list of places needs no binding. Cleanup of a call agrees if each release agrees. Here the only temporaries due for release come from arguments, so cleanup needs no hidden variable.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.Stable MojoGrimoire.Soundness.ReceiverFree.now MojoGrimoire.Soundness.ReceiverFree.Stable.operand
Agreement covers the location of a variable, the result of an expression and its value at every fuel. No expression here invokes a late getter or a truth test that copies a struct. Consequently the two evaluations produce the same operand, a value or a location.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.Stable.prepare MojoGrimoire.Soundness.ReceiverFree.arguments MojoGrimoire.Soundness.ReceiverFree.callEq
Preparing one argument preserves agreement, including the location passed to a mutable parameter. The arguments agree in order, and so do the call and its cleanup, whether the result is used or discarded.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.logicEq MojoGrimoire.Soundness.ReceiverFree.binaryEq
For `and` and `or`, both evaluations make the same choice about running the right operand. For the other binary operators, both evaluate the two operands before loading either.
:::

:::readable MojoGrimoire.Soundness.ReceiverFree.Stable.direct MojoGrimoire.Soundness.ReceiverFree.stable MojoGrimoire.Soundness.ReceiverFree.erase
An expression other than a call gives its value directly as its result. Combining the rules for each expression form gives agreement with and without the receiver binding, including every change to ordinary parameters.
:::

```pins
MojoGrimoire.Soundness.ReceiverFree 12407211138865782958

MojoGrimoire.Soundness.ReceiverFree.scalar 9037753532046817302

MojoGrimoire.Soundness.ReceiverFree.Same 17095926920481511262

MojoGrimoire.Soundness.ReceiverFree.Same.bindEq 9182373908159163105

MojoGrimoire.Soundness.ReceiverFree.Same.bind 6057493631232209546

MojoGrimoire.Soundness.ReceiverFree.Same.nested 16159276481670438754

MojoGrimoire.Soundness.ReceiverFree.Same.any 6157629179055997966

MojoGrimoire.Soundness.ReceiverFree.Same.pure 10443219946078344917

MojoGrimoire.Soundness.ReceiverFree.Same.out 6358152829729386215

MojoGrimoire.Soundness.ReceiverFree.Simple 3937791939890455591

MojoGrimoire.Soundness.ReceiverFree.Ready 8769973490575533473

MojoGrimoire.Soundness.ReceiverFree.Simple.load 580210420920452875

MojoGrimoire.Soundness.ReceiverFree.Ready.load 17775773304232768902

MojoGrimoire.Soundness.ReceiverFree.loopEq 17252497976795091245

MojoGrimoire.Soundness.ReceiverFree.loadsEq 12999751820138410169

MojoGrimoire.Soundness.ReceiverFree.emptyDrops 1480059650220892109

MojoGrimoire.Soundness.ReceiverFree.dropsEq 18283363887734785012

MojoGrimoire.Soundness.ReceiverFree.cleanup 9890886950409556875

MojoGrimoire.Soundness.ReceiverFree.Stable 3720111637954258851

MojoGrimoire.Soundness.ReceiverFree.now 1694209443313979180

MojoGrimoire.Soundness.ReceiverFree.Stable.operand 8920377814794412784

MojoGrimoire.Soundness.ReceiverFree.Stable.prepare 762389101918258037

MojoGrimoire.Soundness.ReceiverFree.arguments 2714678080403983005

MojoGrimoire.Soundness.ReceiverFree.callEq 12936831614638256289

MojoGrimoire.Soundness.ReceiverFree.logicEq 11572119430991124907

MojoGrimoire.Soundness.ReceiverFree.binaryEq 3575356322750871115

MojoGrimoire.Soundness.ReceiverFree.Stable.direct 8571185155219638147

MojoGrimoire.Soundness.ReceiverFree.stable 9886003920034551982

MojoGrimoire.Soundness.ReceiverFree.erase 6879070891256828476
```
