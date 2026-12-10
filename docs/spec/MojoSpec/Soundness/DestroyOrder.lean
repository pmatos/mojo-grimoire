import VersoManual
import MojoGrimoire.Soundness.DestroyOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of destruction" =>

:::moduleDocs
:::

The order in which values that die together are destroyed, stated over the machines that the destructions leave: the store and the lines printed, so that the order shows in what destructors print as well as in what they change. Every way of destroying several values destroys them one at a time, in the order of its list, each from the machine that the one before it leaves: the values that an operation drops; the values that a call made, the last made first; the drop statements of a block, each before the statements that follow it; and the variables that a function still owns when it returns. A struct with no destructor destroys its fields in the order of their declaration. Destroying a value first takes it out of its place, so its destructor runs from a machine in which that place holds nothing. Which values each list holds, and so the order in which, say, the parameters and the local variables of a function die after their last use, is a property of the points of destruction, not stated here.

:::readable MojoGrimoire.Soundness.InOrder MojoGrimoire.Soundness.InOrder.runs
*Definition: runs in order.* Runs of one action on the items of a list are in order when the first runs from the machine they start from, each later one from the machine that the one before it leaves, and the description of the end holds of the machine that the last one leaves. Acting on the items of a list in turn runs the actions in order.
:::

:::readable MojoGrimoire.Soundness.destroyRefOrder MojoGrimoire.Soundness.destroyRef_skip
*One destruction.* When a place holds a value, or the destruction is unconditional, the place is first left holding what is left of the value once it is taken, which holds nothing, and the value is destroyed from that machine, with no line printed in between. A conditional destruction of a place that holds nothing destroys nothing and changes nothing.
:::

:::readable MojoGrimoire.Soundness.dropPlace MojoGrimoire.Soundness.dropPlace_located MojoGrimoire.Soundness.dropAllOrder
*The order of an operation's drops.* One drop locates its place and destroys the value it holds. The places that an operation drops are destroyed in the order of their list, each from the machine that the one before it leaves.
:::

:::readable MojoGrimoire.Soundness.dropMadeOne MojoGrimoire.Soundness.dropMadeOrder MojoGrimoire.Soundness.dropMadeOrder_noBack
*The order in which the values a call made die.* Once the call is done, the temporaries of the elements of `Int`s passed `mut` are written back first. Then the values that the call made, the temporaries of its arguments and the hidden variables it fills, are destroyed, the last made first, each from the machine that the one before it leaves.
:::

:::readable MojoGrimoire.Soundness.dropStmtRun MojoGrimoire.Soundness.dropStmtOrder
*The order of a drop statement.* `drop p` drops `p` as an operation does, and `dropIfPresent p` destroys what `p` holds only if it holds anything. In a block, a drop statement's destruction runs from the machine the block starts from, and the rest of the block runs from the machine it leaves, with the same variables in scope; a run of drop statements therefore destroys its places in the order of the statements.
:::

:::readable MojoGrimoire.Soundness.destroyOwnedOrder
*The order of what a function owns when it returns.* The variables that the function owns are destroyed, each only if it holds something, in the reverse of the order in which its scope lists them, each from the machine that the one before it leaves. A scope lists the local variables, the last declared first, before the parameters, in their order, so the parameters die first, the last first, and then the local variables, the first declared first.
:::

:::readable MojoGrimoire.Soundness.fieldsOrder MojoGrimoire.Soundness.declaredFieldsOrder
*Theorem: the fields of a struct with no destructor die in the order of their declaration.* A whole value of a struct with no destructor is destroyed by destroying its fields in the order that the value holds them, each from the machine that the one before it leaves. A complete value holds its fields in the order of their declaration, so they die in that order.
:::

```pins
MojoGrimoire.Soundness.InOrder 807225602751412155

MojoGrimoire.Soundness.InOrder.runs 18077688719617118813

MojoGrimoire.Soundness.destroyRefOrder 256101353551273453

MojoGrimoire.Soundness.destroyRef_skip 6498542552424469253

MojoGrimoire.Soundness.dropPlace 11154971333870512500

MojoGrimoire.Soundness.dropPlace_located 1186475533089242364

MojoGrimoire.Soundness.dropAllOrder 14132284456341468827

MojoGrimoire.Soundness.dropMadeOne 11993837290545639884

MojoGrimoire.Soundness.dropMadeOrder 5028734655134827213

MojoGrimoire.Soundness.dropMadeOrder_noBack 11354604219128712829

MojoGrimoire.Soundness.dropStmtRun 8099331267648675167

MojoGrimoire.Soundness.dropStmtOrder 17313969132097916891

MojoGrimoire.Soundness.destroyOwnedOrder 508840121250511456

MojoGrimoire.Soundness.fieldsOrder 12712925315089568136

MojoGrimoire.Soundness.declaredFieldsOrder 13857207144856858778
```
