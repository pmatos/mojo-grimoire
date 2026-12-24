import VersoManual
import MojoGrimoire.Parse.Hashing
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Hashing a value" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.hashNames MojoGrimoire.Parse.hashConversion
*Rule: `hash(x)`.* The call reads $`x`, a value of a type that has a hash,
and gives a `UInt64`. The hash of a vector is outside the subset. A literal is
hashed as the value that it becomes where nothing gives it a type. `hash[HasherType=DefaultHasher](x)` is the same call, in a file that
imports `DefaultHasher`. `DefaultHasher()` is a new hasher there.
:::

:::readable MojoGrimoire.Parse.hashUpdate MojoGrimoire.Parse.placeValue MojoGrimoire.Parse.hashingCall
*Rule: `x.__hash__(hasher)`.* The call takes $`x` into the hasher. For a
struct it calls the `__hash__` that the struct declares. The other types of
`MojoGrimoire.Parse.hashable` have a `__hash__` of their own, which a string
literal and the literal of a number do not. `hasher._update_with_simd(x)`
takes a number, and `hasher.update(b)` the bytes of the view $`b`, as those of a
string: `hasher.update(s.as_bytes())` does what `s.__hash__(hasher)` does.
:::

:::readable MojoGrimoire.Parse.withHash MojoGrimoire.Parse.hashedField
*Rule: a struct without a `__hash__`.* A struct that conforms to `Hashable`
and declares no `__hash__` gives its fields to the hasher in order. When the
type of a field has no hash, the struct may be declared, and Mojo rejects a
program that runs a function which hashes one of its values.
:::

```pins
MojoGrimoire.Parse.hashNames 15339863948967343654

MojoGrimoire.Parse.hashConversion 770866708586139666

MojoGrimoire.Parse.hashUpdate 2632021151706366204

MojoGrimoire.Parse.placeValue 15498059477092665006

MojoGrimoire.Parse.hashingCall 5808785015479954409

MojoGrimoire.Parse.withHash 12323881189923945604

MojoGrimoire.Parse.hashedField 2384479856079322481
```
