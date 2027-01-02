import VersoManual
import MojoGrimoire.Elab.FinallyAssigns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A cleanup that assigns to a field" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.Stmt.holdsReturn MojoGrimoire.Elab.blockHoldsReturn MojoGrimoire.Elab.Stmt.fills MojoGrimoire.Elab.blockFills MojoGrimoire.Elab.Stmt.refills MojoGrimoire.Elab.blockRefills
*Definition: a cleanup that fills a value.* A `finally` fills a parameter when it assigns to the parameter or to a part of it, and the
statements that it belongs to hold a `return`.
:::

:::readable MojoGrimoire.Elab.settledParam
*Rule: a filled `deinit` parameter dies whole.* The fields of a `deinit` parameter die one by one, each after its last use. If a `finally`
fills the parameter after a `return`, they do not: the value is whole again at the end of the cleanup, and it dies there as a `var` parameter does. The closure itself does not die in its body: it keeps what the body
puts in it.
:::

```pins
MojoGrimoire.Elab.Stmt.holdsReturn 13734119271888266800

MojoGrimoire.Elab.blockHoldsReturn 18350042211584849535

MojoGrimoire.Elab.Stmt.fills 15590371175473655022

MojoGrimoire.Elab.blockFills 4023849673366013984

MojoGrimoire.Elab.Stmt.refills 5720354138982356801

MojoGrimoire.Elab.blockRefills 4001654110575205940

MojoGrimoire.Elab.settledParam 1594370326667031594
```
