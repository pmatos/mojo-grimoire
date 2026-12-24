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
outside the subset there.
:::

:::readable MojoGrimoire.Parse.loopKeyword MojoGrimoire.Parse.ownBinding MojoGrimoire.Parse.loopTarget
*Definition: the target of a loop.* A `for` binds its target as it is written
after `for`, `for var` or `for ref`. The target of a tuple's parts is a hidden
variable that holds the tuple, and one statement for each part. The target
that is a place, as in `for s.a in xs`, is a hidden variable too, and a
statement that stores it into the place. A `var` in front of the whole target
counts as the one after `for` (`ownBinding`).
:::

```pins
MojoGrimoire.Parse.namePattern 14738819433745163933

MojoGrimoire.Parse.boundIn 9488832972277617623

MojoGrimoire.Parse.loopKeyword 8685138237801835804

MojoGrimoire.Parse.loopTarget 15564130356019611959

MojoGrimoire.Parse.targetPlace 11182673665458028737

MojoGrimoire.Parse.ownBinding 12622066531170457196
```
