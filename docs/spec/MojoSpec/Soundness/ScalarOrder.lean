import VersoManual
import MojoGrimoire.Soundness.ScalarOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of evaluation" =>

:::moduleDocs (fingerprint := "3710608715096856347")
:::

The order in which operands and arguments are evaluated and read, stated over the machines that the runs of an operation's parts leave: the store and the lines printed. A variable as an operand is located, not read, and an operand that is no place, literal or transfer, and is not a subscript read late is evaluated at once, the calls in it with their effects; when no call in an operand runs code of a struct, no operand is read late. An arithmetic or comparison operator evaluates its left operand, then its right one from the machine the left one leaves, and reads both from the machine the right one leaves, so a write to a variable by a call in the right operand shows in the value of the left one. `and` and `or` read their left operand as soon as it is evaluated, before the right one runs; the right one runs only when the left one does not decide. A call evaluates its arguments left to right, each from the machine the one before it leaves, reads them from the machine the last one leaves, and runs its function from there. `print` evaluates its arguments in the same way, reads them all from the machine the last one leaves, and writes its line there, after every line its arguments wrote. Each read changes nothing, so the order of the reads among themselves does not show.

:::readable MojoGrimoire.Soundness.Loads MojoGrimoire.Soundness.Loads.read (fingerprint := "9717811462685046116")
*Definition: an operand that loads.* It is a scalar value, or a part of a cell, a field or a list element, that holds a scalar. Reading it gives its value and changes nothing.
:::

:::readable MojoGrimoire.Soundness.operandNow (fingerprint := "8671258812526375564")
An operand that is no place, and is not read late, is evaluated at once, the calls in it with their effects, and the operand is what it evaluates to.
:::

:::readable MojoGrimoire.Soundness.binaryOrder (fingerprint := "10532119316439348008")
*The order of an arithmetic or comparison operator.* Its left operand is evaluated from the machine the operation starts from; its right operand is evaluated from the machine the left one leaves; both operands are then read from the machine the right one leaves, and the operator applies to the values read, from that machine. Any description of the runs of the two operands, and of the operator on the values read, gives one of the whole operation.
:::

:::readable MojoGrimoire.Soundness.logicTail MojoGrimoire.Soundness.logicOrder (fingerprint := "4931001797200271210")
*The order of `and` and `or`.* The left operand is evaluated from the machine the operation starts from, and read, with no change, from the machine it leaves. When its truth decides the operation, `False` for `and` and `True` for `or`, the operation gives it and changes nothing more; otherwise the right operand runs from that machine and gives the result.
:::

:::readable MojoGrimoire.Soundness.PendingLoads MojoGrimoire.Soundness.PendingAt.loads MojoGrimoire.Soundness.PendingAt.loadsTyped MojoGrimoire.Soundness.PendingLoads.read MojoGrimoire.Soundness.PendingLoads.rank MojoGrimoire.Soundness.loadArgs_loads (fingerprint := "8148434080378676281")
*Definition: an evaluated argument that loads.* It is the copy or the load of an operand that loads, a value, or a cell passed by reference, of a variable or of a temporary; every evaluated argument of a scalar parameter or of a struct parameter loads. Reading it gives its value and changes nothing, so reading the evaluated arguments of a call gives their values, whatever the order of the reads.
:::

:::readable MojoGrimoire.Soundness.callEnd MojoGrimoire.Soundness.callOrder (fingerprint := "17371806920677407129")
*The order of a call.* Its arguments are evaluated, left to right, from the machine the call starts from, in the order of a call's arguments. They are read, with no change, from the machine the last one leaves, and the function runs from that machine on the values read, then destroys its result when the call is a statement, and the temporaries it made for its arguments, the last made first. Any description of the runs of the arguments and of the function gives one of the whole call.
:::

:::readable MojoGrimoire.Soundness.printPart MojoGrimoire.Soundness.printPart_operand MojoGrimoire.Soundness.PartLoads MojoGrimoire.Soundness.partText (fingerprint := "12187665981708493853")
*Definition: an argument of `print`, evaluated.* A string literal is kept as it is; any other argument is evaluated into an operand, not read. An evaluated argument loads when it is a string literal or an operand of some type, and its text is the literal, or the text of the value the operand reads.
:::

:::readable MojoGrimoire.Soundness.partsOrder MojoGrimoire.Soundness.partsDone MojoGrimoire.Soundness.printOrder (fingerprint := "17487767323399276423")
*The order of `print`.* Its first argument is evaluated, without being read, from the machine the statement starts from, and the others, left to right, from the machine the one before leaves. Every evaluated argument is then read, with no change, from the machine the last one leaves, and the line of their texts, separated by spaces, is written there, after every line the arguments wrote. Any description of the runs of the arguments gives one of the whole statement, which keeps the variables in scope.
:::
