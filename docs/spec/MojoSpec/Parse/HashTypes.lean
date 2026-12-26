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

:::readable MojoGrimoire.Parse.anyHasher
*Definition: any hasher.* A parameter `h: Some[Hasher]` has a type of which a function
knows only the three methods of `Hasher`.
:::

:::readable MojoGrimoire.Parse.hashable MojoGrimoire.Parse.hashedTy
*Definition: types whose values have a hash.* These are the numbers, `Bool`
and `String`, the lists, arrays, tuples and optional values of such types, the views of them and of a text,
the sets whose elements can be copied, the dictionaries whose values have a hash,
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

A dictionary gives one number too, the exclusive or of a number for each entry. An entry
gives its key and then its value to a hasher of its own. If $`h` is the hash of that, the number is
`((h ^ (h << 16)) ^ 89869747) * 3644798167`, as a `UInt64`. So `{1: 2, 3: 4}` and
`{3: 4, 1: 2}` have one hash, and `{1: 2}` and `{2: 1}` have two.
:::

```pins
MojoGrimoire.Parse.anyHasher 4279193482157955984

MojoGrimoire.Parse.hasherSource 13643845763984021609

MojoGrimoire.Parse.hasherDecl 781792090131496284

MojoGrimoire.Parse.hashable 17327269545331537766

MojoGrimoire.Parse.hashParts 7252347385436295954

MojoGrimoire.Parse.hashSource 17206113239087855397

MojoGrimoire.Parse.hashDecl 13531701414207269498

MojoGrimoire.Parse.hashPart 13743385716503908704

MojoGrimoire.Parse.hashedTy 15614569490078859298
```
