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
key and the value $`e`, but not in its own iterable.
:::

:::readable MojoGrimoire.Parse.placelessCall MojoGrimoire.Parse.placelessTarget? MojoGrimoire.Parse.placelessPart? MojoGrimoire.Parse.storedNowhere
*Rule: a target that finds no place.* A target that is an expression with a value of
its own, as `1` in `[a for (a, 1) in xs]`, is read as a value after the iterable. Then
the program is rejected with `immutablePlace`.
:::

```pins
MojoGrimoire.Parse.compClauses 16685619944271604283

MojoGrimoire.Parse.startsComprehension 5976343924884523302

MojoGrimoire.Parse.compEnd 9451876139931209771

MojoGrimoire.Parse.comprehension? 9531270716882622725
```
