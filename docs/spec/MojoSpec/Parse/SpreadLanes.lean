import VersoManual
import MojoGrimoire.Parse.SpreadLanes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Moving lanes to places with gaps" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.spreadLanes MojoGrimoire.Parse.isWhole
*Rule: which vector moves.* The number of lanes is that of the offsets, or for `unsafe_strided_store` that of the value.
`unsafe_strided_load` needs it in brackets. A single offset moves a single number. A literal number becomes a vector whose
lanes all have its value.

- An argument that is missing, or the missing width of a load, is `arityMismatch`.
- A value that does not have the type of its parameter is `typeMismatch`, as is the pointer when it leads to a `Bool` or to a
  value that is no number, or when it only reads and the method writes.
- Offsets that are floating-point numbers are `violatedConstraint`.
:::

```pins

MojoGrimoire.Parse.spreadLanes 9821643069036104454

MojoGrimoire.Parse.isWhole 16079606206085297187
```
