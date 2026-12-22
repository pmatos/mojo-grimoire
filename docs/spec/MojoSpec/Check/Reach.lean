import VersoManual
import MojoGrimoire.Check.Reach
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Literal conditions and reachable paths" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.FlowLiteral MojoGrimoire.Check.FlowLiteral.truth MojoGrimoire.Check.FlowLiteral.unary MojoGrimoire.Check.FlowLiteral.ordered MojoGrimoire.Check.FlowLiteral.binary MojoGrimoire.Check.flowLiteral
A Boolean literal, an integer literal, arithmetic on integer literals, comparisons of two such integers or two Booleans, and a sign, negation or a truth test of one of these values can decide a path. Arithmetic keeps the exact integer until conversion. For example, `2 + 3 < 4` rules out a branch. A test of a variable leaves both paths possible, even when its initial value is a literal.
:::

:::readable MojoGrimoire.Check.canTake MojoGrimoire.Check.State.taking MojoGrimoire.Check.shortCircuit
A literal condition keeps only the edge for its value. No inner test can reopen an unreachable path. Names and types are still required along every path. In `False and x` and `True or x` the right operand is skipped for flow. A conjunction or disjunction used as the condition of a statement still leaves both branches possible.
:::

```pins
MojoGrimoire.Check.FlowLiteral 16601176972134882798

MojoGrimoire.Check.FlowLiteral.truth 2489539420729308594

MojoGrimoire.Check.FlowLiteral.unary 12949281147467918709

MojoGrimoire.Check.FlowLiteral.ordered 14474836102337982540

MojoGrimoire.Check.FlowLiteral.binary 14965046167851695920

MojoGrimoire.Check.flowLiteral 15738800490261863229

MojoGrimoire.Check.canTake 1443787267504349214

MojoGrimoire.Check.State.taking 15629380531322479015

MojoGrimoire.Check.shortCircuit 11028467990831368069
```
