import VersoManual
import MojoGrimoire.Parse.Orderings
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of orderings: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.orderingNext MojoGrimoire.Parse.orderingValue MojoGrimoire.Parse.orderingParams MojoGrimoire.Parse.orderingArguments
*Definition: orderings of atomic operations.*

$$`\begin{array}{lcl}
\mathit{ordering} & ::= & \mathsf{Ordering}^? . x \mid e \\
\mathit{orderings} & ::= & [\mathsf{ordering} = \mathit{ordering}] \\
& \mid & [(\mathsf{success\_ordering} = \mathit{ordering} \mid \mathsf{failure\_ordering} = \mathit{ordering} \mid \mathsf{weak} = b)^+]
\end{array}`

They stand between the name of an operation of an `Atomic` and its arguments. The second form
is that of `compare_exchange`, whose parameters are separated by commas and come in any
order, each at most once. One that is not written is `sequential`, and `weak` is `False`. A
name that the operation does not have, or a `weak` that is no `Bool`, is `noMatchingMethod`.
A name after the dot that is no ordering is an unknown attribute.

*Note.* A weak comparison may fail for no reason. Here it never does. A
`failure_ordering` that releases is outside the subset.
:::

:::readable MojoGrimoire.Parse.fenceNext MojoGrimoire.Parse.fenceCall
*Definition: a fence.*

$$`\mathit{fence} ::= \mathsf{fence}~([(\mathsf{ordering} =)^? \mathit{ordering}])^?~()`

`fence` is this function where the file imports it. It takes no argument in parentheses,
`arityMismatch`, and a value in brackets of another type is `typeMismatch`. A `fence` that is
`relaxed` is outside the subset.
:::

```pins

MojoGrimoire.Parse.orderingNext 686419236940288346

MojoGrimoire.Parse.orderingValue 4356622825580608916

MojoGrimoire.Parse.orderingParams 3065814576008620783

MojoGrimoire.Parse.orderingArguments 18281828233942433715

MojoGrimoire.Parse.fenceNext 735889989253213215

MojoGrimoire.Parse.fenceCall 12867200082988634967
```
