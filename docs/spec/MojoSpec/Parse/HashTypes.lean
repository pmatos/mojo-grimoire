import VersoManual
import MojoGrimoire.Parse.HashTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of hashers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.hasherSource MojoGrimoire.Parse.hasherDecl
*Definition: a hasher.* A hasher is a struct with one hidden field, its
state, and a method `finish`, which gives the hash of what it has taken and
leaves the hasher as it was. It can be moved and not copied.
:::

:::readable MojoGrimoire.Parse.hashable MojoGrimoire.Parse.hashedTy
*Definition: types whose values have a hash.* These are the numbers, `Bool`
and `String`, the lists, arrays, tuples and optional values of such types, the views of them and of a text,
the sets whose elements can be copied,
and the structs that conform to `Hashable`. A pointer has no hash. The origins in a type do not
count for the hash of its values.
:::

:::readable MojoGrimoire.Parse.hashParts MojoGrimoire.Parse.hashPart MojoGrimoire.Parse.hashSource MojoGrimoire.Parse.hashDecl
*Rule: the hash of a value.* `hash(x)` starts a hasher, takes $`x` into it
and gives the hash of its state. A list, an array and a tuple give their
elements in order, without their number. So `hash((1, 2))` equals
`hash([1, 2])` for a `List[Int]`. A view of a list gives the number of its elements as an `Int` and then the
elements, so its hash is not that of the list. A `StaticString` and a view of a text give their text, as a `String` does. An optional value gives 1 and then what it
holds, or 0 when it is empty. A variant gives the number of the type of its
value, counted from 0, as a `UInt8`, and then the value. A set gives the exclusive or of the hashes of
its elements, so their order does not count.
:::

```pins
MojoGrimoire.Parse.hasherSource 13643845763984021609

MojoGrimoire.Parse.hasherDecl 10839014413173682934

MojoGrimoire.Parse.hashable 17327269545331537766

MojoGrimoire.Parse.hashParts 11155038445964407452

MojoGrimoire.Parse.hashSource 6738393493002757500

MojoGrimoire.Parse.hashDecl 10724557182640091477

MojoGrimoire.Parse.hashPart 13743385716503908704

MojoGrimoire.Parse.hashedTy 15614569490078859298
```
