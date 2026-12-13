import VersoManual
import MojoGrimoire.Soundness.ListElementBorrow
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Borrowing a list element for mutation" =>

:::moduleDocs
:::

In `bump(xs[i])`, suppose the parameter is a mutable integer
and `xs` is a list of integers. The argument lends the element
itself to the function. It remains at its location in the list.

:::readable MojoGrimoire.Soundness.CheckedListElement MojoGrimoire.Soundness.checkListElementArgument (pin := MojoGrimoire.Soundness.Strict) (pin := MojoGrimoire.Soundness.ScalarAccess)
Let `xs` directly name a local variable or parameter of type
`List[Int]` or `List[Bool]`, without a `ref` binding. Passing one of its
elements to a mutable parameter requires permission to change the list.
The index must have type `Int` and the element must have the parameter's
type. The indexed place is recorded for later reading. On a reachable
path in the flow phase, the list must be initialized.
:::

:::readable MojoGrimoire.Soundness.CheckedListElement.apart (pin := MojoGrimoire.Check.ListBorrow)
In a valid call, no other argument may borrow that variable directly
or pass any element of it to a mutable parameter. This holds
on either side of the mutable element, even across intervening arguments.
Copying a scalar element by value does not count as a borrow.
:::

:::readable MojoGrimoire.Soundness.prepareArg_listElement (pin := MojoGrimoire.Soundness.Overwrites) (pin := MojoGrimoire.Soundness.OverwritesAt) (pin := MojoGrimoire.Soundness.RunEnd)
On a reachable path, preparing the argument in a matching frame
evaluates the index. Under the scalar call assumptions, computing
the index may overwrite scalar cells but leaves the list intact.
If preparation succeeds, the argument names the caller's cell
followed by one element step, which reaches a scalar of the
parameter's type. Preparation may also stop at an index out of bounds
or for lack of fuel or stack.
:::

```pins
MojoGrimoire.Soundness.CheckedListElement 15540889223290868552

MojoGrimoire.Soundness.checkListElementArgument 1472180825996923491

MojoGrimoire.Soundness.Strict 6545945447193186614

MojoGrimoire.Soundness.ScalarAccess 6546593601179981310

MojoGrimoire.Soundness.CheckedListElement.apart 6801430184515045925

MojoGrimoire.Check.ListBorrow 18338966295451154169

MojoGrimoire.Soundness.prepareArg_listElement 17485843173296921130

MojoGrimoire.Soundness.Overwrites 7030808580236977810

MojoGrimoire.Soundness.RunEnd 1187765836148913997

MojoGrimoire.Soundness.OverwritesAt 8704389062946917866
```
