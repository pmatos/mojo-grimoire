import VersoManual
import MojoGrimoire.Parse.Patterns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of names that a statement binds" =>

:::moduleDocs
:::

`var`, `ref` and `for` bind one name, the parts of a tuple or the elements of a sequence.

:::readable MojoGrimoire.Parse.namePattern MojoGrimoire.Parse.targetPlace MojoGrimoire.Parse.partOfCall MojoGrimoire.Parse.atPartName MojoGrimoire.Parse.boundIn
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
part, except inside parentheses. A part is a name, a place that exists
already, such as `s.a` or `xs[0]`, or any other expression (`targetPlace`). A
call may find a place, before the value, or after it where a `var` or a `ref`
stands before the pattern. Storing into an expression that finds no place is an
error.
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

MojoGrimoire.Parse.namePattern 829954053781012201

MojoGrimoire.Parse.boundIn 9488832972277617623

MojoGrimoire.Parse.loopKeyword 8685138237801835804

MojoGrimoire.Parse.loopTarget 8682492669674094604

MojoGrimoire.Parse.targetPlace 6676427353584687570

MojoGrimoire.Parse.ownBinding 12622066531170457196

MojoGrimoire.Parse.storeTarget 13548497694716843041

MojoGrimoire.Parse.isField 9090406361014153256

MojoGrimoire.Parse.partOfCall 3030674992685360229

MojoGrimoire.Parse.atPartName 13167619487089838380
```
