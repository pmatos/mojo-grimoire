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

:::readable MojoGrimoire.Check.canTake MojoGrimoire.Check.shortCircuit
A literal condition keeps only the edge for its value. No inner test can reopen an unreachable path. Names and types are still required along every path. In `False and x` and `True or x` the right operand is skipped for flow. A conjunction or disjunction used as the condition of a statement still leaves both branches possible.
:::

:::readable MojoGrimoire.Check.checkCallee
*The effect of a call.* A call of a function that raises needs permission to
raise its type of error, and marks the edge that it leaves by. In a handler that
no error reaches the result of such a call has no value, so a call that gives
one is `uninitializedUse`.
:::

```pins
MojoGrimoire.Check.FlowLiteral 16601176972134882798

MojoGrimoire.Check.FlowLiteral.truth 5520459582159077229

MojoGrimoire.Check.FlowLiteral.unary 9870913300342118500

MojoGrimoire.Check.FlowLiteral.ordered 14853269369632154268

MojoGrimoire.Check.FlowLiteral.binary 7944979259846879009

MojoGrimoire.Check.flowLiteral 6067727566268822519

MojoGrimoire.Check.canTake 1204952262743461286

MojoGrimoire.Check.shortCircuit 18196642858729402467

MojoGrimoire.Check.checkCallee 13510549583762924776
```
