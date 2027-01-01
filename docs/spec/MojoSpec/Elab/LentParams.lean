import VersoManual
import MojoGrimoire.Elab.LentParams
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments lent to generic parameters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.lentKey MojoGrimoire.Elab.isLentKey MojoGrimoire.Elab.withLent MojoGrimoire.Elab.firstKey MojoGrimoire.Elab.seenIn MojoGrimoire.Elab.isLent
*Definition: a lent argument.* An argument for a `read` parameter is lent when the declared type of the parameter is a type parameter of the
function or of the struct of a method. The function then takes a reference to it, for an `Int` too. So `h(v.n)` keeps
`v` alive until `h` returns when the declaration is `def h[S: Intable](x: S)`, and only until `v.n` is read when it is `def h(x: Int)`. The order in which the call gives its arguments does not matter.
The program lists these parameters by the name of the function. While a function is made explicit, the program shows only its own variables among those that
generic code never moves.
:::

```pins
MojoGrimoire.Elab.isLentKey 3313159407718207522

MojoGrimoire.Elab.lentKey 16465210024734747541

MojoGrimoire.Elab.withLent 10210316937653817763

MojoGrimoire.Elab.firstKey 57835475297390138

MojoGrimoire.Elab.seenIn 7693970278998667714

MojoGrimoire.Elab.isLent 16809122640992943426
```
