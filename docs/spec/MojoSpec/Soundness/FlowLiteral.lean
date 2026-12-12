import VersoManual
import MojoGrimoire.Soundness.FlowLiteral
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Execution of literal tests" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.Literal.value MojoGrimoire.Soundness.Literal.direct MojoGrimoire.Soundness.Literal.result MojoGrimoire.Soundness.Literal.operand MojoGrimoire.Soundness.Literal.load
A literal expression produces a value. Using that expression as a result or as an operand and loading it later gives the same value at every budget that allows those steps to finish.
:::

:::readable MojoGrimoire.Soundness.Literal.negation MojoGrimoire.Soundness.Literal.operation MojoGrimoire.Soundness.Literal.literalRead
Negation, truth conversion and arithmetic preserve the values calculated from literals, including when a truth test destroys its temporary. Each comparison gives the same Boolean as the corresponding order test. At any fuel and stack depth, evaluating one of these expressions preserves the machine and delivers the predicted value, or exhausts resources.
:::

:::readable MojoGrimoire.Soundness.Executes.withValue MojoGrimoire.Soundness.Executes.condition
When read-only execution determines a value, a successful execution satisfies its original guarantees together with that value. In particular a completed Boolean condition always takes a possible edge.
:::

```pins
MojoGrimoire.Soundness.Literal.value 9325458706809304427

MojoGrimoire.Soundness.Literal.direct 6200500166694931272

MojoGrimoire.Soundness.Literal.result 1266333855030963264

MojoGrimoire.Soundness.Literal.operand 9588027881815469333

MojoGrimoire.Soundness.Literal.load 741969688315584962

MojoGrimoire.Soundness.Literal.negation 13572407852354952049

MojoGrimoire.Soundness.Literal.operation 9035907083772855415

MojoGrimoire.Soundness.Literal.literalRead 17591361955427850703

MojoGrimoire.Soundness.Executes.withValue 14228499301697406754

MojoGrimoire.Soundness.Executes.condition 212765016092915095
```
