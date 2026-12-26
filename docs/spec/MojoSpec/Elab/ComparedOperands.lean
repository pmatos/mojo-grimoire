import VersoManual
import MojoGrimoire.Elab.ComparedOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operands that are only looked at" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.looksOnly MojoGrimoire.Elab.comparedArgs MojoGrimoire.Elab.methodArgs
*Definition: compared pointers.* An operator on pointers to any origin only looks at them, whether a
variable holds one or a call gives it. Such an operand keeps nothing alive until the operator is done.
:::

```pins
MojoGrimoire.Elab.looksOnly 11472141387984951341

MojoGrimoire.Elab.comparedArgs 9302006875797119802

MojoGrimoire.Elab.methodArgs 14100810006966549842
```
