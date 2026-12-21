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

MojoGrimoire.Elab.OperandPlan.call 16152615877925452295

MojoGrimoire.Elab.CallPlan.cons 11118343184938368268

MojoGrimoire.Elab.CallPlan.binary 12880613373452389415

MojoGrimoire.Elab.CallPlan.unary 5189780045973966061

MojoGrimoire.Elab.planCall 11266064130522841242

MojoGrimoire.Elab.planOperands 5493768472043691595

MojoGrimoire.Elab.elabPrepared 5198232709026754917

MojoGrimoire.Elab.elabExpr_eq_prepared 13845833746996273864
```
