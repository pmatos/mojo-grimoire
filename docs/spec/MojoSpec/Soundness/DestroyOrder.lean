import VersoManual
import MojoGrimoire.Soundness.DestroyOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of destruction" =>

:::moduleDocs (fingerprint := "18000749636525276475")
:::

The order in which values that die together are destroyed, stated over the machines that the destructions leave: the store and the lines printed, so that the order shows in what destructors print as well as in what they change. Every way of destroying several values destroys them one at a time, in the order of its list, each from the machine that the one before it leaves: the values that an operation drops; the values that a call made, the last made first; the drop statements of a block, each before the statements that follow it; and the variables that a function still owns when it returns. A struct with no destructor destroys its fields in the order of their declaration. Destroying a value first takes it out of its place, so its destructor runs from a machine in which that place holds nothing. Which values each list holds, and so the order in which, say, the parameters and the local variables of a function die after their last use, is a property of the points of destruction, not stated here.

:::readable MojoGrimoire.Soundness.InOrder MojoGrimoire.Soundness.InOrder.runs (fingerprint := "165549269674462521")
*Definition: runs in order.* Runs of one action on the items of a list are in order when the first runs from the machine they start from, each later one from the machine that the one before it leaves, and the description of the end holds of the machine that the last one leaves. Acting on the items of a list in turn runs the actions in order.
:::

:::readable MojoGrimoire.Soundness.destroyRefOrder MojoGrimoire.Soundness.destroyRef_skip (fingerprint := "7365591609180908023")
*One destruction.* When a place holds a value, or the destruction is unconditional, the place is first left holding what is left of the value once it is taken, which holds nothing, and the value is destroyed from that machine, with no line printed in between. A conditional destruction of a place that holds nothing destroys nothing and changes nothing.
:::

:::readable MojoGrimoire.Soundness.dropPlace MojoGrimoire.Soundness.dropPlace_located MojoGrimoire.Soundness.dropAllOrder (fingerprint := "10411957732022094655")
*The order of an operation's drops.* One drop locates its place and destroys the value it holds. The places that an operation drops are destroyed in the order of their list, each from the machine that the one before it leaves.
:::

:::readable MojoGrimoire.Soundness.dropMadeOne MojoGrimoire.Soundness.dropMadeOrder MojoGrimoire.Soundness.dropMadeOrder_noBack (fingerprint := "7660254030860231364")
*The order in which the values a call made die.* Once the call is done, the temporaries of the elements of `Int`s passed `mut` are written back first. Then the values that the call made, the temporaries of its arguments and the hidden variables it fills, are destroyed, the last made first, each from the machine that the one before it leaves.
:::

:::readable MojoGrimoire.Soundness.dropStmtRun MojoGrimoire.Soundness.dropStmtOrder (fingerprint := "11656603580171137219")
*The order of a drop statement.* `drop p` drops `p` as an operation does, and `dropIfPresent p` destroys what `p` holds only if it holds anything. In a block, a drop statement's destruction runs from the machine the block starts from, and the rest of the block runs from the machine it leaves, with the same variables in scope; a run of drop statements therefore destroys its places in the order of the statements.
:::

:::readable MojoGrimoire.Soundness.destroyOwnedOrder (fingerprint := "508840121250511456")
*The order of what a function owns when it returns.* The variables that the function owns are destroyed, each only if it holds something, in the reverse of the order in which its scope lists them, each from the machine that the one before it leaves. A scope lists the local variables, the last declared first, before the parameters, in their order, so the parameters die first, the last first, and then the local variables, the first declared first.
:::

:::readable MojoGrimoire.Soundness.fieldsOrder MojoGrimoire.Soundness.declaredFieldsOrder (fingerprint := "17599129466075785857")
*Theorem: the fields of a struct with no destructor die in the order of their declaration.* A whole value of a struct with no destructor is destroyed by destroying its fields in the order that the value holds them, each from the machine that the one before it leaves. A complete value holds its fields in the order of their declaration, so they die in that order.
:::
