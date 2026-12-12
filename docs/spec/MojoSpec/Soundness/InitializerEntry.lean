import VersoManual
import MojoGrimoire.Soundness.InitializerEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Entry and exit of an explicit initializer" =>

:::moduleDocs
:::

An initializer builds its receiver through the parameter `out self`. Its other parameters must have names distinct from the receiver's name and from each other.

:::readable MojoGrimoire.Soundness.accepted_initializer_block
In a valid program, the selected initializer has distinct parameter names, result type `None` and no reference origin. Its body passes lifetime validation starting with just those parameters in scope. When every `break` and `continue` belongs to a loop and the end of the body is reachable, the bindings at the end satisfy the same exit rules as at a bare return.
:::

```pins
MojoGrimoire.Soundness.accepted_initializer_block 3665297246147118558
```
