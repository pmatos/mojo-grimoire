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

:::readable MojoGrimoire.Parse.hashable
*Definition: types whose values have a hash.* These are the numbers, `Bool`
and `String`, the lists, arrays, tuples and optional values of such types,
and the structs that conform to `Hashable`.
:::

:::readable MojoGrimoire.Parse.hashParts MojoGrimoire.Parse.hashSource MojoGrimoire.Parse.hashDecl
*Rule: the hash of a value.* `hash(x)` starts a hasher, takes $`x` into it
and gives the hash of its state. A list, an array and a tuple give their
elements in order, without their number. So `hash((1, 2))` equals
`hash([1, 2])` for a `List[Int]`. An optional value gives 1 and then what it
holds, or 0 when it is empty.
:::

```pins
MojoGrimoire.Parse.hasherSource 13643845763984021609

MojoGrimoire.Parse.hasherDecl 10839014413173682934

MojoGrimoire.Parse.hashable 5687222711704880127

MojoGrimoire.Parse.hashParts 9618984588535653182

MojoGrimoire.Parse.hashSource 6738393493002757500

MojoGrimoire.Parse.hashDecl 1761957960622503809
```
