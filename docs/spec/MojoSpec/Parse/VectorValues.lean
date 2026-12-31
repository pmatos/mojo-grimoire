import VersoManual
import MojoGrimoire.Parse.VectorValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that become vectors" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.filled? MojoGrimoire.Parse.filled MojoGrimoire.Parse.fillsVector MojoGrimoire.Parse.vectorCall
*Rule: one value for every lane.* Where a vector is expected, a literal of a
number converts to the type of its lanes and stands in each of them. So does a
number of exactly that type. An $`\mathsf{Int}` in a variable is no literal and
does so only for lanes of the type $`\mathsf{Int}`. A floating-point literal
for integer lanes and a $`\mathsf{Bool}` for boolean ones are
`violatedConstraint`, and any other value is a type mismatch.
:::

:::readable MojoGrimoire.Parse.vectorOfLanes
*Rule: a list literal for a vector.* A list literal becomes a vector when it
has an element for each lane, each of which converts to the type of the lanes.
Otherwise it is `noMatchingInit`, found at instantiation when only the number of
elements is wrong. A fraction among lanes of integers is found there too, as `violatedConstraint`.
:::

```pins

MojoGrimoire.Parse.filled? 12011631497282790514

MojoGrimoire.Parse.filled 11818921463478486380

MojoGrimoire.Parse.fillsVector 2821068139224556804

MojoGrimoire.Parse.vectorCall 1096233082557542855

MojoGrimoire.Parse.vectorOfLanes 5647422132673189030
```
