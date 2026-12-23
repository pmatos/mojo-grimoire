import VersoManual
import MojoGrimoire.Parse.Comprehension
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of comprehensions" =>

:::moduleDocs
:::

A list literal and a list comprehension begin alike. A `for` after the first
element, outside the brackets in it, makes the list a comprehension.

:::readable MojoGrimoire.Parse.compClauses MojoGrimoire.Parse.startsComprehension MojoGrimoire.Parse.comprehension?
*Definition: comprehensions.*
$$`\begin{array}{lcl}
\mathit{comprehension} & ::= & [\,e~\mathit{for}~\mathit{clause}^*\,] \\
\mathit{clause} & ::= & \mathit{for} \mid \mathsf{if}~o \\
\mathit{for} & ::= & \mathsf{for}~(\mathsf{var} \mid \mathsf{ref})^?~\mathit{pattern}~\mathsf{in}~o
\end{array}`
The first clause is a `for`. An iterable and a condition $`o` are expressions
other than a conditional, so an `if` after one begins the next clause. The
names that a `for` binds are known in the clauses after it and in the element
$`e`, but not in its own iterable.
:::

```pins
MojoGrimoire.Parse.compClauses 16310980074842004698

MojoGrimoire.Parse.startsComprehension 5397797634554289490

MojoGrimoire.Parse.comprehension? 4683917405891625102
```
