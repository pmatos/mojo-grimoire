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
uses that follow the expression. These two questions can be answered
separately.
:::

:::readable MojoGrimoire.Elab.OperandPlan.call MojoGrimoire.Elab.CallPlan.cons
A call takes its possible origins from its arguments. An argument
passed by reference keeps those slots alive through the operation.
When the arguments are evaluated, each also keeps alive what the
later arguments will use.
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

MojoGrimoire.Elab.OperandPlan 17037583613772352671

MojoGrimoire.Elab.OperandPlan.call 9099093061933173509

MojoGrimoire.Elab.CallPlan.cons 10346776780906162450

MojoGrimoire.Elab.CallPlan.binary 13386376492806963292

MojoGrimoire.Elab.CallPlan.unary 5189780045973966061

MojoGrimoire.Elab.planCall 14979212602306406621

MojoGrimoire.Elab.planOperands 3689650057231391060

MojoGrimoire.Elab.elabPrepared 16090593072856825403

MojoGrimoire.Elab.elabExpr_eq_prepared 13845833746996273864
```
