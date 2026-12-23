import VersoManual
import MojoGrimoire.Parse.Hashing
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Hashing a value" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.hashConversion
*Rule: `hash(x)`.* The call reads $`x`, a value of a type that has a hash,
and gives a `UInt64`. The hash of a vector is outside the subset. A literal is hashed as the value that it becomes where nothing gives it a
type.
:::

:::readable MojoGrimoire.Parse.hashUpdate MojoGrimoire.Parse.placeValue MojoGrimoire.Parse.hashingCall
*Rule: `x.__hash__(hasher)`.* The call takes $`x` into the hasher. For a
struct it calls the `__hash__` that the struct declares. The other types of
`MojoGrimoire.Parse.hashable` have a `__hash__` of their own, which a string
literal does not.
:::

:::readable MojoGrimoire.Parse.withHash MojoGrimoire.Parse.hashedField
*Rule: a struct without a `__hash__`.* A struct that conforms to `Hashable`
and declares no `__hash__` gives its fields to the hasher in order. When the
type of a field has no hash, the struct may be declared, and hashing one of
its values is rejected.
:::

```pins

MojoGrimoire.Parse.hashConversion 7478269525017046715

MojoGrimoire.Parse.hashUpdate 2534478394320191113

MojoGrimoire.Parse.placeValue 15044300402352252986

MojoGrimoire.Parse.hashingCall 1936645829392795073

MojoGrimoire.Parse.withHash 12160784702146896636

MojoGrimoire.Parse.hashedField 12752935588590783879
```
