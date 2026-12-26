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

:::readable MojoGrimoire.Parse.placelessCall MojoGrimoire.Parse.placelessTarget? MojoGrimoire.Parse.placelessPart? MojoGrimoire.Parse.storedNowhere
*Rule: a target that finds no place.* A target that is an expression with a value of
its own, as `1` in `[a for (a, 1) in xs]`, is read as a value after the iterable. Then
the program is rejected with `immutablePlace`.
:::

```pins
MojoGrimoire.Parse.compClauses 2571284415612181801

MojoGrimoire.Parse.startsComprehension 5976343924884523302

MojoGrimoire.Parse.compEnd 9451876139931209771

MojoGrimoire.Parse.comprehension? 7164097532127554231

MojoGrimoire.Parse.placelessCall 2328123579429118160

MojoGrimoire.Parse.placelessTarget? 12206619242557458038

MojoGrimoire.Parse.placelessPart? 10283466583074877720

MojoGrimoire.Parse.storedNowhere 2803649604417987739
```
