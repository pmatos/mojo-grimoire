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
When the arguments are evaluated, each also keeps alive what the
later arguments will use. A last copy can leave its original due for
release at the next late getter. Each operand takes its own group of
these releases, leaving the other groups for the operands that follow.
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

MojoGrimoire.Elab.OperandPlan 7319881892635158008

MojoGrimoire.Elab.OperandPlan.call 79317687721398407

MojoGrimoire.Elab.CallPlan.cons 8838889489613891777

MojoGrimoire.Elab.CallPlan.binary 6148858603334048991

MojoGrimoire.Elab.CallPlan.unary 5189780045973966061

MojoGrimoire.Elab.planCall 14979212602306406621

MojoGrimoire.Elab.planOperands 13680530634104843998

MojoGrimoire.Elab.elabPrepared 16090593072856825403

MojoGrimoire.Elab.elabExpr_eq_prepared 13845833746996273864
```
