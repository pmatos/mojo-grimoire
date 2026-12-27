import VersoManual
import MojoGrimoire.Elab.CapturedNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a closure captured by reference" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.refMark MojoGrimoire.Elab.heldNames MojoGrimoire.Elab.nameInside MojoGrimoire.Elab.bodyEnv
*Definition: the variables of a body.* The types of the variables in a body are at first those of its parameters. They also say which
variables are `ref` variables. In a closure, each variable that it captured by `imm`, `mut` or `ref` is one, for `self`
too.
:::

```pins
MojoGrimoire.Elab.refMark 1176608025155957421

MojoGrimoire.Elab.heldNames 17050896475377094611

MojoGrimoire.Elab.nameInside 2171897560492754966

MojoGrimoire.Elab.bodyEnv 4540706471527832159
```
