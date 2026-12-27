import VersoManual
import MojoGrimoire.Parse.ClosureEnds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which closures end a value" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.heldNumber MojoGrimoire.Parse.TyEnv.closureEnd?
*Rule: a closure in `deinit_with`.* The closure `f` in `c^.deinit_with(f)` may refer to variables around it, and may change
those that it holds by `mut`:

```
var total = 0
def add(var x: L) {mut total}:
    total += x.n
    x^.close()

owner^.deinit_with(add)
```

It takes one value, or a key and a value for a dictionary, each as `var` or borrowed. A closure that raises is a
`typeMismatch`. For a variant, the type of its parameter says which of the types the variant must hold.
:::

```pins
MojoGrimoire.Parse.heldNumber 6270284733326528488

MojoGrimoire.Parse.TyEnv.closureEnd? 8449195120962393230
```
