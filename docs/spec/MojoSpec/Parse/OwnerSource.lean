import VersoManual
import MojoGrimoire.Parse.OwnerSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Single owners" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.singleOwnerSource
*Rule: what every single owner has.* `OwnedPointer(v)` moves `v` to memory of its own.

- `o[]` is the place of the value. It can be changed where `o` can. Another value in `o`
  invalidates a reference to it.
- `o.ptr()` is a pointer to the value.
- The end of the owner destroys the value and gives the memory back.
- `o^.into_inner()` moves the value out, and `o^.deinit_with(f)` gives it to `f` with no
  move. Both give the memory back.
- `OwnedPointer(init_with=f)` owns what `f()` gives, with no move, and
  `OwnedPointer(unsafe_from_raw_pointer=p)` owns the value that `p` points to.
:::

:::readable MojoGrimoire.Parse.copiedOwnerSource MojoGrimoire.Parse.writtenSingleSource
*Rule: what depends on the value.* `OwnedPointer(other=o)` owns a copy of the value of `o`,
which must be one that can be copied. An owner is written as its value.
:::

:::readable MojoGrimoire.Parse.singleOwnerDecl
*Definition: the type.* `OwnedPointer[T]` is a struct that is moved and never copied,
whatever $`T` is. It passes in registers. Two owners cannot be compared.
:::

```pins
MojoGrimoire.Parse.singleOwnerSource 12032707141214150935

MojoGrimoire.Parse.copiedOwnerSource 11906374261328103320

MojoGrimoire.Parse.writtenSingleSource 12903789728091246099

MojoGrimoire.Parse.singleOwnerDecl 16272217220457502779
```
