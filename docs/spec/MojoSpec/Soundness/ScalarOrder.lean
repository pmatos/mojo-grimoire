import VersoManual
import MojoGrimoire.Soundness.ScalarOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of evaluation" =>

:::moduleDocs
:::

The order in which operands and arguments are evaluated and read, stated over the machines that the runs of an operation's parts leave: the store and the lines printed. A variable as an operand is located, not read, and an operand that is no place, literal or transfer, and is not a subscript read late is evaluated at once, the calls in it with their effects; when no call in an operand runs code of a struct, no operand is read late. An arithmetic or comparison operator evaluates its left operand, then its right one from the machine the left one leaves, and reads both from the machine the right one leaves, so a write to a variable by a call in the right operand shows in the value of the left one. `and` and `or` read their left operand as soon as it is evaluated, before the right one runs; the right one runs only when the left one does not decide. A call evaluates its arguments left to right, each from the machine the one before it leaves, reads them from the machine the last one leaves, and runs its function from there. `print` evaluates its arguments in the same way, reads them all from the machine the last one leaves, and writes its line there, after every line its arguments wrote. Each read changes nothing, so the order of the reads among themselves does not show.

:::readable MojoGrimoire.Soundness.Loads MojoGrimoire.Soundness.Loads.read
*Definition: an operand that loads.* It is a scalar value, or a part of a cell, a field or a list element, that holds a scalar. Reading it gives its value and changes nothing.
:::

:::readable MojoGrimoire.Soundness.operandNow
An operand that is no place, and is not read late, is evaluated at once, the calls in it with their effects, and the operand is what it evaluates to.
:::

:::readable MojoGrimoire.Soundness.binaryOrder
*The order of an arithmetic or comparison operator.* Its left operand is evaluated from the machine the operation starts from; its right operand is evaluated from the machine the left one leaves; both operands are then read from the machine the right one leaves, and the operator applies to the values read, from that machine. Any description of the runs of the two operands, and of the operator on the values read, gives one of the whole operation.
:::

:::readable MojoGrimoire.Soundness.logicTail MojoGrimoire.Soundness.logicOrder
*The order of `and` and `or`.* The left operand is evaluated from the machine the operation starts from, and read, with no change, from the machine it leaves. When its truth decides the operation, `False` for `and` and `True` for `or`, the operation gives it and changes nothing more; otherwise the right operand runs from that machine and gives the result.
:::

:::readable MojoGrimoire.Soundness.PendingLoads MojoGrimoire.Soundness.PendingAt.loads MojoGrimoire.Soundness.PendingAt.loadsTyped MojoGrimoire.Soundness.PendingLoads.read MojoGrimoire.Soundness.PendingLoads.rank MojoGrimoire.Soundness.loadArgs_loads
*Definition: an evaluated argument that loads.* It is the copy or the load of an operand that loads, a value, or a cell passed by reference, of a variable or of a temporary; every evaluated argument of a scalar parameter or of a struct parameter loads. Reading it gives its value and changes nothing, so reading the evaluated arguments of a call gives their values, whatever the order of the reads.
:::

:::readable MojoGrimoire.Soundness.callEnd MojoGrimoire.Soundness.callOrder
*The order of a call.* Its arguments are evaluated, left to right, from the machine the call starts from, in the order of a call's arguments. They are read, with no change, from the machine the last one leaves, and the function runs from that machine on the values read, then destroys its result when the call is a statement, and the temporaries it made for its arguments, the last made first. Any description of the runs of the arguments and of the function gives one of the whole call.
This result applies to a free function with no result origin and no
`out` parameters.
:::

:::readable MojoGrimoire.Soundness.printPart MojoGrimoire.Soundness.printPart_operand MojoGrimoire.Soundness.PartLoads MojoGrimoire.Soundness.partText
*Definition: an argument of `print`, evaluated.* A string literal is kept as it is; any other argument is evaluated into an operand, not read. An evaluated argument loads when it is a string literal or an operand of some type, and its text is the literal, or the text of the value the operand reads.
:::

:::readable MojoGrimoire.Soundness.partsOrder MojoGrimoire.Soundness.partsDone MojoGrimoire.Soundness.printOrder
*The order of `print`.* Its first argument is evaluated, without being read, from the machine the statement starts from, and the others, left to right, from the machine the one before leaves. Every evaluated argument is then read, with no change, from the machine the last one leaves, and the line of their texts, separated by spaces, is written there, after every line the arguments wrote. Any description of the runs of the arguments gives one of the whole statement, which keeps the variables in scope.
:::

```pins
MojoGrimoire.Soundness.Loads 17875033718431114507

MojoGrimoire.Soundness.Loads.read 17319801971010583736

MojoGrimoire.Soundness.operandNow 8671258812526375564

MojoGrimoire.Soundness.binaryOrder 10532119316439348008

MojoGrimoire.Soundness.logicTail 8028682980236950953

MojoGrimoire.Soundness.logicOrder 4929206688862849884

MojoGrimoire.Soundness.PendingLoads 9097942193120785420

MojoGrimoire.Soundness.PendingAt.loads 15722651104139949515

MojoGrimoire.Soundness.PendingAt.loadsTyped 6579752201667988694

MojoGrimoire.Soundness.PendingLoads.read 15921959637661492358

MojoGrimoire.Soundness.PendingLoads.rank 16159766264093775437

MojoGrimoire.Soundness.loadArgs_loads 18277544368175474668

MojoGrimoire.Soundness.callEnd 13800364067972725422

MojoGrimoire.Soundness.callOrder 15564985293017614801

MojoGrimoire.Soundness.printPart 16171152308280447048

MojoGrimoire.Soundness.printPart_operand 13714038579654733651

MojoGrimoire.Soundness.PartLoads 11409546441380654486

MojoGrimoire.Soundness.partText 2259256002042782183

MojoGrimoire.Soundness.partsOrder 1932069062539267646

MojoGrimoire.Soundness.partsDone 10935942537104378391

MojoGrimoire.Soundness.printOrder 10257956091301883582
```
