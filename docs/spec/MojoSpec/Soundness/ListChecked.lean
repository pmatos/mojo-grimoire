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

:::readable MojoGrimoire.Soundness.evalArgs_listReads MojoGrimoire.Soundness.bindCheckedListReads (pin := MojoGrimoire.Soundness.Strict)
On a reachable path in the flow phase, suppose the caller's frame
matches its variables and every parameter is read-only. Successful
argument evaluation leaves the machine unchanged and supplies the
arguments in order without temporaries. Loading and binding them to
the parameters of the signature gives valid parameter cells.
This result concerns entry to the function, before its body runs.
:::

```pins
MojoGrimoire.Soundness.CheckedListArg 7405764812996340203

MojoGrimoire.Soundness.CheckedListArg.borrow 7073273323472431569

MojoGrimoire.Soundness.ScalarAccess 6546593601179981310

MojoGrimoire.Soundness.Strict 6545945447193186614

MojoGrimoire.Soundness.checkListArgument 12679421064870309541

MojoGrimoire.Soundness.checkListArguments 16700904107573227045

MojoGrimoire.Soundness.checkedListCall 18242004700962367634

MojoGrimoire.Soundness.evalArgs_listReads 7751348893392436356

MojoGrimoire.Soundness.bindCheckedListReads 1270388367795150013
```
