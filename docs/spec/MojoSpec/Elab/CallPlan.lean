import VersoManual
import MojoGrimoire.Elab.CallPlan
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Lifetimes of nested calls" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.CallPlan MojoGrimoire.Elab.OperandPlan
The slots a reference may point into depend on the expression and
its bindings. The point at which those slots die also depends on the
uses that follow the expression and any releases due at a getter. These two questions can be answered
separately.
:::

:::readable MojoGrimoire.Elab.OperandPlan.call MojoGrimoire.Elab.CallPlan.cons (pin := MojoGrimoire.Elab.locOperand) (pin := MojoGrimoire.Elab.opDrops) (pin := MojoGrimoire.Elab.originArgs)
A call takes its possible origins from its arguments. An argument
passed by reference keeps those slots alive through the operation.
If a nested call borrows such an argument and the enclosing use
already keeps all its origins alive, none of them dies at the nested
call. A load through a returned reference keeps only the slots owned
by the function for that load. It gives no such guarantee for the
other origins.
Passing a copy to a `var` parameter leaves its source free to die after
the copy, even when the result points into the parameter.
A subscript read late passed `mut` keeps alive what it reads, as
`mutHeld` says, and a call that stores one back destroys what it last
uses itself, before the store (`writesBack`), keeping alive what each
store reads again until it (`backReads`). When the arguments are evaluated, each also keeps alive what the
later arguments will use. A last copy can leave its original due for
release at the next late getter. Each operand takes its own group of
these releases, leaving the other groups for the operands that follow.
In a subscript assignment the literal assigned is built before the index
is read, so what the index reads lives through its build. The right
operand of a reflected operator is read before what the left one reads
late, so what the left one reads lives until then.
A call that gives a value with pointers also takes its origins from what they
may point to.
:::

:::readable MojoGrimoire.Elab.CallPlan.binary MojoGrimoire.Elab.CallPlan.unary MojoGrimoire.Elab.planCall MojoGrimoire.Elab.planOperands MojoGrimoire.Elab.elabPrepared MojoGrimoire.Elab.elabExpr_eq_prepared (pin := MojoGrimoire.Check.union) (pin := MojoGrimoire.Core.tempsIn) (pin := MojoGrimoire.Elab.uses)
For nested calls, the possible origins can be found from the
innermost call outwards, then used to determine the destructions at
each call. Joining groups of possible origins or uses keeps each
slot in its first group, with every occurrence in that group. A later
argument that reads only those slots keeps them live without adding
another occurrence. The hidden variable holding a temporary is filled
after the temporaries of its value. Even at the top of a declaration,
a hidden variable made in an operand and last used by the call dies
with the temporaries the call borrows. Each destruction retains its place
in the order of the operation and its operands. The resulting expression,
its uses, transfers and destructions agree with those of the ordinary
rules for any slots still live afterwards.
:::

```pins
MojoGrimoire.Elab.CallPlan 15449074200743505271

MojoGrimoire.Elab.OperandPlan 1589940211414289270

MojoGrimoire.Elab.OperandPlan.call 7378787135529530944

MojoGrimoire.Elab.CallPlan.cons 5200171032888430760

MojoGrimoire.Elab.CallPlan.binary 10441233670249364805

MojoGrimoire.Elab.CallPlan.unary 1609977610345110841

MojoGrimoire.Elab.planCall 445405618573168967

MojoGrimoire.Elab.planOperands 16215283489170102477

MojoGrimoire.Elab.elabPrepared 16177150801863575059

MojoGrimoire.Elab.elabExpr_eq_prepared 13845833746996273864

MojoGrimoire.Elab.locOperand 2673416528267241083

MojoGrimoire.Elab.opDrops 13939496199142467027

MojoGrimoire.Elab.originArgs 4830623306323580066

MojoGrimoire.Check.union 7682555542793989691

MojoGrimoire.Core.tempsIn 5603544769907274333

MojoGrimoire.Elab.uses 14938893690362699674
```
