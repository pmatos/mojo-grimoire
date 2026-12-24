import VersoManual
import MojoGrimoire.Parse.Orderings
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of orderings: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.orderingNext MojoGrimoire.Parse.orderingArgument MojoGrimoire.Parse.fenceNext MojoGrimoire.Parse.fenceCall
*Definition: orderings of atomic operations.*

$$`\begin{array}{lcl}
\mathit{ordering} & ::= & [\mathsf{ordering} = \mathsf{Ordering}^? . x] \\
\mathit{fence} & ::= & \mathsf{fence}~([\mathsf{Ordering}^? . x])^?~()
\end{array}`

The ordering stands between the name of an operation of an `Atomic` and its
arguments. A `load` cannot release, a `store` cannot acquire, and a `fence` cannot
be `relaxed`, so these are outside the subset.
A name that is no ordering is an unknown attribute.
:::

```pins
MojoGrimoire.Parse.orderingArgument 12942055258014358593

MojoGrimoire.Parse.orderingNext 808374084982224458

MojoGrimoire.Parse.fenceNext 735889989253213215

MojoGrimoire.Parse.fenceCall 14177893277649164363
```
