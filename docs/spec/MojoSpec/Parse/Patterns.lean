import VersoManual
import MojoGrimoire.Parse.Patterns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of names that a statement binds" =>

:::moduleDocs
:::

`var`, `ref` and `for` bind one name, the parts of a tuple or the elements of a sequence.

:::readable MojoGrimoire.Parse.namePattern MojoGrimoire.Parse.targetPlace MojoGrimoire.Parse.boundIn
*Definition: patterns.*
$$`\begin{array}{lcl}
\mathit{pattern} & ::= & \mathit{part}~(,~\mathit{part})^*~,^? \\
\mathit{part} & ::= & (\mathsf{var} \mid \mathsf{ref})^?~(p \mid (\,\mathit{pattern}\,) \mid \mathtt{[}\,\mathit{elements}^?\,\mathtt{]}) \\
\mathit{elements} & ::= & {*}^?~\mathit{part}~(,~{*}^?~\mathit{part})^*~,^?
\end{array}`
A pattern of a single name without a comma is that name. One in brackets names
the elements of a sequence, where at most one part has a `*`. Any other names the
parts of a tuple. The statement or the loop that holds such a pattern stands for
several statements, all at its line. A `for` allows no comma after the last
part, except inside parentheses. A part is a name or a place that exists
already, such as `s.a` or `xs[0]` (`targetPlace`). In brackets it may be any
expression, but storing into one that is no place, such as a literal, is
`immutablePlace`. A place that a call finds is
outside the subset, except in a `for`.
:::

:::readable MojoGrimoire.Parse.loopKeyword MojoGrimoire.Parse.ownBinding MojoGrimoire.Parse.loopTarget MojoGrimoire.Parse.storeTarget MojoGrimoire.Parse.isField
*Definition: the target of a loop.* A `for` binds its target as it is written
after `for`, `for var` or `for ref`. The target of the parts of a tuple or of a
sequence is a hidden variable that holds it, and one statement for each part. The target
that is a place, as in `for s.a in xs`, is a hidden variable too, and a
statement that stores it into the place, which starts the body. Unless the place is a
field of a variable, each round first finds it, as the declaration `ref r = p` does
with a hidden $`r`, and then assigns to $`r`. So the indices in $`p` are
evaluated once in each round. A `var` in front of the whole target
counts as the one after `for` (`ownBinding`).
:::

:::readable MojoGrimoire.Parse.valuePart MojoGrimoire.Parse.starredName? MojoGrimoire.Parse.inLiteral MojoGrimoire.Parse.loopPattern
*Rule: any expression as the target of a loop.* Before the `in` of a `for` may stand any
expression without a comparison. Into one that is no place, as in `for 1 + a in xs`, or an element of a literal, nothing can be
stored: `immutablePlace`, once the names in it and in $`\mathit{xs}` are found, and before the body. In
a pattern outside brackets, `*y` reads the variable $`y`.
:::

```pins

MojoGrimoire.Parse.namePattern 1838306547792947614

MojoGrimoire.Parse.boundIn 9488832972277617623

MojoGrimoire.Parse.loopKeyword 8685138237801835804

MojoGrimoire.Parse.loopTarget 1196603930778768780

MojoGrimoire.Parse.targetPlace 11128785911128732546

MojoGrimoire.Parse.ownBinding 12622066531170457196

MojoGrimoire.Parse.storeTarget 13548497694716843041

MojoGrimoire.Parse.isField 9090406361014153256

MojoGrimoire.Parse.valuePart 12417921413207433713

MojoGrimoire.Parse.starredName? 6377723497511358229

MojoGrimoire.Parse.loopPattern 4202561389307321503

MojoGrimoire.Parse.inLiteral 15616305301540042558
```
