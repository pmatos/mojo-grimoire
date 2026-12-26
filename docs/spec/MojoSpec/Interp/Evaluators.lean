import VersoManual
import MojoGrimoire.Interp.Evaluators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What evaluation passes on: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.Evaluators MojoGrimoire.Interp.Evaluators.outOfFuel
*Definition: evaluation inside a call.* A call of a method and the initializers of a struct
evaluate expressions, operands and further calls with the fuel that is left. With none left,
each of these stops the run with $`\mathsf{outOfFuel}`.
:::

```pins
MojoGrimoire.Interp.Evaluators 14709398379315361909

MojoGrimoire.Interp.Evaluators.outOfFuel 15693578890877760436
```
