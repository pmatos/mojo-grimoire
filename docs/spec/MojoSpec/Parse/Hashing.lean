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
and gives a `UInt64`. A literal is
hashed as the value that it becomes where nothing gives it a type. `hash[HasherType=DefaultHasher](x)` is the same call, in a file that
imports `DefaultHasher`. `DefaultHasher()` is a new hasher there.
:::

:::readable MojoGrimoire.Parse.hashUpdate MojoGrimoire.Parse.fittingHash? MojoGrimoire.Parse.ownHash? MojoGrimoire.Parse.placeValue MojoGrimoire.Parse.isHasher MojoGrimoire.Parse.hasherCall MojoGrimoire.Parse.hashingCall MojoGrimoire.Parse.hashingCall.misfitHash?
*Rule: `x.__hash__(hasher)`.* The call takes $`x` into the hasher. For a
struct it calls the `__hash__` of the struct that fits `Hashable`'s. The other types of
`MojoGrimoire.Parse.hashable` have a `__hash__` of their own, which a string
literal and the literal of a number do not. `hasher._update_with_simd(x)`
takes a number or a vector, and `hasher.update(b)` the bytes of the view $`b`, as those of a
string: `hasher.update(s.as_bytes())` does what `s.__hash__(hasher)` does. When
the hasher is of a type of the program, these are calls of its own methods. The method takes one argument,
`hasher`, `mut`: another number of arguments is `arityMismatch`, and what is no hasher `typeMismatch`. A list of values
that have no hash is `violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.withHash MojoGrimoire.Parse.hashDefault MojoGrimoire.Parse.hashedField
*Rule: a struct without a `__hash__`.* A struct that conforms to `Hashable`
and declares no `__hash__` gives its fields to the hasher in order. So does
`hash` of a struct whose `__hash__` does not fit `Hashable`'s, as one that raises
or takes no hasher. The struct then has both methods. When the
type of a field has no hash, the struct may be declared, and Mojo rejects a
program that runs a function which hashes one of its values.
:::

```pins
MojoGrimoire.Parse.hashingCall.misfitHash? 214256712368591872

MojoGrimoire.Parse.isHasher 11070620634441479510

MojoGrimoire.Parse.hasherCall 11298051072253073499

MojoGrimoire.Parse.hashNames 15339863948967343654

MojoGrimoire.Parse.hashConversion 1039250843440444182

MojoGrimoire.Parse.hashUpdate 18217549971811599979

MojoGrimoire.Parse.placeValue 15498059477092665006

MojoGrimoire.Parse.hashingCall 13101948016984939541

MojoGrimoire.Parse.withHash 4921534761984565997

MojoGrimoire.Parse.hashedField 2384479856079322481

MojoGrimoire.Parse.fittingHash? 8741756514884973775

MojoGrimoire.Parse.ownHash? 15483069458929258816

MojoGrimoire.Parse.hashDefault 13170144146615127972
```
