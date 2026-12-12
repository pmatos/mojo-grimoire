import VersoManual
import MojoGrimoire.Soundness.ListChecked
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Borrowing list variables in a call" =>

:::moduleDocs
:::

A function may borrow the same list twice for reading.
It may also pass a borrowed list on to another function.
For example, if both parameters of `f` are read-only lists of integers,
`f(xs, xs)` can borrow a read-only parameter `xs` of that type.

:::readable MojoGrimoire.Soundness.CheckedListArg MojoGrimoire.Soundness.CheckedListArg.borrow (pin := MojoGrimoire.Soundness.ScalarAccess) (pin := MojoGrimoire.Soundness.Strict)
A list argument here is a variable of type `List[Int]` or `List[Bool]`
passed to a `read` or `mut` parameter of the same type.
The variable is owned or itself a `read` or `mut` parameter.
It contributes a borrow of the whole list.
On a reachable path in the flow phase, the variable must be initialized.
:::

:::readable MojoGrimoire.Soundness.checkListArgument MojoGrimoire.Soundness.checkListArguments
Suppose each argument names a variable that is not a reference bound
with `ref`, and each parameter borrows a list of integers or booleans.
Successful argument validation requires the declared types to match,
even for an empty list. A variable passed to a `mut` parameter must
allow changes. There is one argument for each parameter, and the places
to read are recorded in argument order.
:::

:::readable MojoGrimoire.Soundness.checkedListCall
A valid call with a resolved signature satisfies argument validation
from the state at entry to the call. This applies to a declared `len`
like any other function. For list variables as above, the call also
requires every occurrence of a repeated argument to be a read.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.rootBorrow_reads
Two borrows of one cell must both be reads. For a repeated variable
this follows from the call's exclusivity rule. Different variable names
can also reach the same cell, for example when forwarding two read-only
parameters. In a valid frame, distinct variables bound directly at that
root must both be read-only, so neither allows a mutable borrow.
:::

:::readable MojoGrimoire.Soundness.bindParams_listRoot MojoGrimoire.Soundness.evalArgs_listBorrows (pin := MojoGrimoire.Soundness.Strict)
On a reachable path in the flow phase, suppose the caller's frame
matches its variables and all arguments borrow list variables as above.
Successful argument evaluation leaves the machine unchanged and supplies
the arguments in order without temporaries. Binding each parameter uses
the original cell of its argument, even for a mutable borrow.
:::

:::readable MojoGrimoire.Soundness.bindCheckedListBorrows MojoGrimoire.Soundness.bindCheckedListReads
For such a call, evaluating, loading and binding the arguments gives
valid parameter cells and leaves the store unchanged. A call with only
read-only parameters is one case. A call that reads one list and
mutably borrows a different list is another. This result concerns
entry to the function, before its body runs.
:::

```pins
MojoGrimoire.Soundness.CheckedListArg 7405764812996340203

MojoGrimoire.Soundness.CheckedListArg.borrow 7073273323472431569

MojoGrimoire.Soundness.ScalarAccess 6546593601179981310

MojoGrimoire.Soundness.Strict 6545945447193186614

MojoGrimoire.Soundness.checkListArgument 12679421064870309541

MojoGrimoire.Soundness.checkListArguments 16700904107573227045

MojoGrimoire.Soundness.checkedListCall 18242004700962367634

MojoGrimoire.Soundness.ScalarFrame.rootBorrow_reads 18322055232299876959

MojoGrimoire.Soundness.bindParams_listRoot 13922286382214740589

MojoGrimoire.Soundness.evalArgs_listBorrows 18120394589858401945

MojoGrimoire.Soundness.bindCheckedListBorrows 12039766000704269791

MojoGrimoire.Soundness.bindCheckedListReads 1270388367795150013
```
