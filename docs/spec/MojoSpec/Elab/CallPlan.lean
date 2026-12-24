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

:::readable MojoGrimoire.Elab.OperandPlan.call MojoGrimoire.Elab.CallPlan.cons
A call takes its possible origins from its arguments. An argument
passed by reference keeps those slots alive through the operation.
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

:::readable MojoGrimoire.Elab.CallPlan.binary MojoGrimoire.Elab.CallPlan.unary MojoGrimoire.Elab.planCall MojoGrimoire.Elab.planOperands MojoGrimoire.Elab.elabPrepared MojoGrimoire.Elab.elabExpr_eq_prepared
For nested calls, the possible origins can be found from the
innermost call outwards, then used to determine the destructions at
each call. The resulting expression, its uses, transfers and
destructions agree with those of the ordinary rules for any slots
still live afterwards.
:::

```pins
MojoGrimoire.Elab.CallPlan 15449074200743505271

MojoGrimoire.Elab.OperandPlan 1589940211414289270

MojoGrimoire.Elab.OperandPlan.call 14254142801209745318

MojoGrimoire.Elab.CallPlan.cons 10087635815483971421


MojoGrimoire.Elab.CallPlan.binary 15572142606381336225

MojoGrimoire.Elab.CallPlan.unary 1609977610345110841

MojoGrimoire.Elab.planCall 445405618573168967

MojoGrimoire.Elab.planOperands 16215283489170102477

MojoGrimoire.Elab.elabPrepared 16177150801863575059

MojoGrimoire.Elab.elabExpr_eq_prepared 13845833746996273864
```
