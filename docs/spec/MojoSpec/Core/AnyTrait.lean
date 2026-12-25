import VersoManual
import MojoGrimoire.Core.AnyTrait
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters of any writer or hasher" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.anyHasherName MojoGrimoire.Core.openTrait? MojoGrimoire.Core.opensAny
*Definition: a parameter of any writer or any hasher.* `Some[Writer]` and `Some[Hasher]`
each have an opaque type. A place of any type with the trait can be passed `mut` to
such a parameter, which then names that place, and what a call does to it is done by the
methods of the type of the place.
:::

```pins
MojoGrimoire.Core.anyHasherName 654745757003223591

MojoGrimoire.Core.openTrait? 13480765070998687529

MojoGrimoire.Core.opensAny 2629618408145959111
```
