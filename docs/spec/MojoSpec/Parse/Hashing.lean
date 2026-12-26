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

:::readable MojoGrimoire.Parse.hashUpdate MojoGrimoire.Parse.fittingHash? MojoGrimoire.Parse.ownHash? MojoGrimoire.Parse.placeValue MojoGrimoire.Parse.isHasher MojoGrimoire.Parse.hasherCall MojoGrimoire.Parse.hashingCall
*Rule: `x.__hash__(hasher)`.* The call takes $`x` into the hasher. For a
struct it calls the `__hash__` of the struct that fits `Hashable`'s. The other types of
`MojoGrimoire.Parse.hashable` have a `__hash__` of their own, which a string
literal and the literal of a number do not. `hasher._update_with_simd(x)`
takes a number or a vector, and `hasher.update(b)` the bytes of the view $`b`, as those of a
string: `hasher.update(s.as_bytes())` does what `s.__hash__(hasher)` does. When
the hasher is of a type of the program, these are calls of its own methods.
`b.hash(x)`, where $`b` makes hashers, is the hash of $`x` by a new one. A part of a value whose type has no hash is a
`violatedConstraint` when a function that hashes the value runs.
:::

:::readable MojoGrimoire.Parse.unfitHash?
*Rule: a call of `__hash__` that does not fit.* The method of a type of the library takes one
argument, `hasher`. With none or with two the call is an `arityMismatch`. The hasher is a place
that can change, or else the call is an `immutablePlace`, and its type conforms to `Hasher`,
or else it is a `typeMismatch`. Then a value that holds one without a hash is a
`violatedConstraint`, and an `unprovenConstraint` when only a type parameter lacks the bound.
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
MojoGrimoire.Parse.unfitHash? 8128967354695576991

MojoGrimoire.Parse.isHasher 11070620634441479510

MojoGrimoire.Parse.hasherCall 11298051072253073499

MojoGrimoire.Parse.hashNames 15339863948967343654

MojoGrimoire.Parse.hashConversion 1283537407745750427

MojoGrimoire.Parse.hashUpdate 7169299025884453526

MojoGrimoire.Parse.placeValue 15498059477092665006

MojoGrimoire.Parse.hashingCall 17034579318716756591

MojoGrimoire.Parse.withHash 4921534761984565997

MojoGrimoire.Parse.hashedField 2384479856079322481

MojoGrimoire.Parse.fittingHash? 8741756514884973775

MojoGrimoire.Parse.ownHash? 15483069458929258816

MojoGrimoire.Parse.hashDefault 13170144146615127972
```
