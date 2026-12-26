import VersoManual
import MojoGrimoire.Parse.StoreTargets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that no subscript is stored into" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.lacksStore MojoGrimoire.Parse.onlyStores MojoGrimoire.Parse.storesInValue
*Rule: assignment to a subscript of no place.* A struct with a setter alone has no place `s[i]`, and
`s[i] = v` is a `missingMethod`, also in `q[0][i] = v`, where a getter gives the struct. When the
struct has both methods and the getter of `q` gives a new value that no setter of `q` takes back,
`q[0][i] = v` would change a value that cannot change, which is an `immutablePlace`. A dictionary has no
setter when its keys or values cannot be destroyed, and the assignment is then a `violatedConstraint`, or an
`unprovenConstraint` for a type parameter.
:::

```pins
MojoGrimoire.Parse.lacksStore 6486501799260981201

MojoGrimoire.Parse.onlyStores 17242909298399915641

MojoGrimoire.Parse.storesInValue 14468420169259116683
```
