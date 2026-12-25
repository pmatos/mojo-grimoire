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

```pins

MojoGrimoire.Parse.namePattern 1838306547792947614

MojoGrimoire.Parse.boundIn 9488832972277617623

MojoGrimoire.Parse.loopKeyword 8685138237801835804

MojoGrimoire.Parse.loopTarget 15624936695214708163

MojoGrimoire.Parse.targetPlace 11128785911128732546

MojoGrimoire.Parse.ownBinding 12622066531170457196

MojoGrimoire.Parse.storeTarget 7390400722632021347

MojoGrimoire.Parse.isField 9090406361014153256
```
