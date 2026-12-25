import VersoManual
import MojoGrimoire.Parse.DefaultInits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The initializer that `Defaultable` gives" =>

:::moduleDocs
:::

A struct that is `Defaultable` can be made without arguments, `S()`, even if it
declares no initializer for that.

:::readable MojoGrimoire.Parse.withDefaultInit MojoGrimoire.Parse.supplyDefaultInits
*Definition: the derived initializer.* A struct that conforms to
`Defaultable`, itself or through a trait, and has no initializer that takes
nothing gets one. It makes the fields in their order, each as $`T()` of its
type $`T` does. It stands beside the struct's other initializers, so that a
construction chooses among all of them. One whose parameters all have default
values fits $`S()` as well, which makes that call ambiguous. When the type of
a field is not `Defaultable` the struct still conforms, and only the
construction $`S()` is an error, `violatedConstraint`.
:::

```pins
MojoGrimoire.Parse.withDefaultInit 5875885734149731834

MojoGrimoire.Parse.supplyDefaultInits 14032983776111886818
```
