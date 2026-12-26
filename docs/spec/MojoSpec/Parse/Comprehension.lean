import VersoManual
import MojoGrimoire.Parse.Comprehension
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of comprehensions" =>

:::moduleDocs
:::

A literal in brackets or braces and a comprehension begin alike. A `for` after the
first element, outside the brackets in it, makes a comprehension.

:::readable MojoGrimoire.Parse.compClauses MojoGrimoire.Parse.startsComprehension MojoGrimoire.Parse.compEnd MojoGrimoire.Parse.comprehension?
*Definition: comprehensions.*
$$`\begin{array}{lcl}
\mathit{comprehension} & ::= & [\,e~\mathit{for}~\mathit{clause}^*\,]
  \mid \{\,e~\mathit{for}~\mathit{clause}^*\,\} \mid \{\,e : e~\mathit{for}~\mathit{clause}^*\,\} \\
\mathit{clause} & ::= & \mathit{for} \mid \mathsf{if}~o \\
\mathit{for} & ::= & \mathsf{for}~(\mathsf{var} \mid \mathsf{ref})^?~\mathit{pattern}~\mathsf{in}~o
\end{array}`
The first clause is a `for`. An iterable and a condition $`o` are expressions
other than a conditional, so an `if` after one begins the next clause. The
names that a `for` binds are known in the clauses after it and in the element, the
key and the value $`e`, but not in its own iterable. A part of a pattern may be a
place that exists already, as in `[1 for a[0] in xs]`, which each round assigns to.
:::

```pins
MojoGrimoire.Parse.compClauses 14551909778379308156

MojoGrimoire.Parse.startsComprehension 5976343924884523302

MojoGrimoire.Parse.compEnd 9451876139931209771

MojoGrimoire.Parse.comprehension? 7164097532127554231

```
