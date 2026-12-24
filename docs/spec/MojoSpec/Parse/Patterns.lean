import VersoManual
import MojoGrimoire.Parse.Patterns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of names that a statement binds" =>

:::moduleDocs
:::

`var`, `ref` and `for` bind one name, or the parts of a tuple.

:::readable MojoGrimoire.Parse.namePattern MojoGrimoire.Parse.targetPlace MojoGrimoire.Parse.boundIn
*Definition: patterns.*
$$`\begin{array}{lcl}
\mathit{pattern} & ::= & \mathit{part}~(,~\mathit{part})^*~,^? \\
\mathit{part} & ::= & (\mathsf{var} \mid \mathsf{ref})^?~(p \mid (\,\mathit{pattern}\,))
\end{array}`
A pattern of a single name without a comma is that name. Any other names the
parts of a tuple, and the statement or the loop that holds it stands for
several statements, all at its line. A `for` allows no comma after the last
part, except inside parentheses. A part is a name or a place that exists
already, such as `s.a` or `xs[0]` (`targetPlace`). A place that a call finds is
outside the subset, except in a `for`.
:::

:::readable MojoGrimoire.Parse.loopKeyword MojoGrimoire.Parse.ownBinding MojoGrimoire.Parse.loopTarget MojoGrimoire.Parse.storeTarget MojoGrimoire.Parse.isField
*Definition: the target of a loop.* A `for` binds its target as it is written
after `for`, `for var` or `for ref`. The target of a tuple's parts is a hidden
variable that holds the tuple, and one statement for each part. The target
that is a place, as in `for s.a in xs`, is a hidden variable too, and a
statement that stores it into the place, which starts the body. Unless the place is a
field of a variable, each round first finds it, as the declaration `ref r = p` does
with a hidden $`r`, and then assigns to $`r`. So the indices in $`p` are
evaluated once in each round. A `var` in front of the whole target
counts as the one after `for` (`ownBinding`).
:::

```pins
MojoGrimoire.Parse.namePattern 12964739752207162876

MojoGrimoire.Parse.boundIn 9488832972277617623

MojoGrimoire.Parse.loopKeyword 8685138237801835804

MojoGrimoire.Parse.loopTarget 13295603753697206510

MojoGrimoire.Parse.targetPlace 11128785911128732546

MojoGrimoire.Parse.ownBinding 12622066531170457196

MojoGrimoire.Parse.storeTarget 13548497694716843041

MojoGrimoire.Parse.isField 9090406361014153256
```
