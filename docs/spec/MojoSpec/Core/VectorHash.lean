import VersoManual
import MojoGrimoire.Core.VectorHash
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The hash of a vector" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.Hasher.lanes MojoGrimoire.Core.Hasher.encoding
*Vectors.* The lanes of a vector are taken two at a time, from the lane 0 on.

- Two lanes of at most 64 bits are two words taken at once. A word has the bits of the
  lane's encoding, where both zeros of a floating-point type are the positive one.
- Of wider lanes, each is taken as a number of its type is.
:::

```pins
MojoGrimoire.Core.Hasher.encoding 7716792674128912819

MojoGrimoire.Core.Hasher.lanes 5352204450744633449
```
