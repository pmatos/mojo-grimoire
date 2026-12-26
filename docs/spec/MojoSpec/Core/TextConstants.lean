import VersoManual
import MojoGrimoire.Core.TextConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The numbers of a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.textNumbers MojoGrimoire.Core.textNumber?
*Definition: the numbers of `String`.* Eight constants of the type `Int` say how a
`String` keeps its text:

- `INLINE_CAPACITY` is 23, the most bytes that a `String` keeps in itself;
- `INLINE_LENGTH_START` is 56 and `INLINE_LENGTH_MASK` is `0x1F << 56`: they find the
  length of such a text in the last word;
- `REF_COUNT_SIZE` is 8, the bytes before a shared text that count its owners;
- `FLAG_HAS_NUL_TERMINATOR` is $`2^{61}`, `FLAG_IS_REF_COUNTED` is $`2^{62}` and
  `FLAG_IS_INLINE` is $`-2^{63}`, three bits of the last word;
- `_niche_flags` is $`-2^{62}`.

Each but the last has a second name, as `_inline_capacity` is for the first. They
may be named on the type or on a `String`, which is not read. They are known
at compile time, so an assignment to one is `immutablePlace` and a call of one is
`missingMethod`.
:::

```pins
MojoGrimoire.Core.textNumbers 10724619647463033485

MojoGrimoire.Core.textNumber? 15737426550351840065
```
