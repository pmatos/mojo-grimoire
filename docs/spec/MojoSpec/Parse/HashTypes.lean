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

:::readable MojoGrimoire.Parse.hashable MojoGrimoire.Parse.heldHashable MojoGrimoire.Parse.hashedTy
*Definition: types whose values have a hash.* These are the numbers, `Bool`
and `String`, the lists, arrays, tuples and optional values of such types, the views of them and of a text,
the sets whose elements can be copied, the dictionaries whose values have a hash,
and the structs that conform to `Hashable`. A struct with that trait only from an extension
gives a value that holds it no hash (`heldHashable`). A pointer has no hash. The origins in a type do not
count for the hash of its values.
:::

:::readable MojoGrimoire.Parse.hashParts MojoGrimoire.Parse.hashSource
*Rule: the hash of a value.* `hash(x)` starts a hasher, takes $`x` into it
and gives the hash of its state. A list, an array and a tuple give their
elements in order, without their number. So `hash((1, 2))` equals
`hash([1, 2])` for a `List[Int]`. A view gives the number of its elements before them, so its hash is not that of the list, except one of a text, which
gives its bytes. A `StaticString` gives its text, as a `String` does. An optional value gives 1 and then what it
holds, or 0 when it is empty. A variant gives the number of the type of its
value, counted from 0, as a `UInt8`, and then the value. A set gives the exclusive or of the hashes of
its elements, so their order does not count.

A dictionary gives one number too, the exclusive or of a number for each entry. An entry
gives its key and then its value to a hasher of its own. If $`h` is the hash of that, the number is
`((h ^ (h << 16)) ^ 89869747) * 3644798167`, as a `UInt64`. So `{1: 2, 3: 4}` and
`{3: 4, 1: 2}` have one hash, and `{1: 2}` and `{2: 1}` have two. The hash goes through the entries as a
loop over `items()` does, so a call that needs it is a `violatedConstraint` for a dictionary
whose values cannot be copied, although that conforms to `Hashable`.
:::

:::readable MojoGrimoire.Parse.hashBuilderSource MojoGrimoire.Parse.hashBuilderDecl MojoGrimoire.Parse.namedHasher MojoGrimoire.Parse.hasherOf?
*Definition: what makes hashers.* `DefaultHashBuilder[H]` is a type whose value `b` gives a new
hasher `H()` with `b.build_hasher()`. Its value is made from no arguments and can be
copied. $`H` must be `Defaultable`, `Hasher` and `Deinitable`. `Dict`, `Set` and `Counter` have such a type
as their last parameter, and `DefaultHashBuilder[DefaultHasher]` where a program gives none. So
`Dict[Int, Int]` and `Dict[Int, Int, DefaultHashBuilder[DefaultHasher]]` are one type. Two tables with
different hashers have two types, and neither converts to the other.
:::

:::readable MojoGrimoire.Parse.ownHashSource MojoGrimoire.Parse.ownHashName MojoGrimoire.Parse.ownTableSource
*Rule: tables with a hasher of the program.* A `Dict`, a `Set` or a `Counter` with
`DefaultHashBuilder[H]` hashes a key as `b.hash(key)` does. That makes a hasher `H()`, takes the key into it, calls
`finish` and destroys the hasher. This happens at the same operations as with the library's
hasher, once for each. So a program sees when a table hashes a key if the methods of $`H`
print. A copy, `==`, an `update` from a table of the same type, `popitem` and the `pop` of a set
hash nothing. The place of an entry follows from its hash, but the order of a table is the
order in which its keys came.
:::

:::readable MojoGrimoire.Parse.hashBuilderText MojoGrimoire.Parse.builderText
*Rule: the name of what makes hashers.* The name of a table's type says it with the hasher of
the program, or with that of the library, `std.hash._ahash.AHasher`.
:::

:::readable MojoGrimoire.Parse.ownPairSource
*Rule: the hash of a table with a hasher of the program.* In the hash of a dictionary, each
entry gives its key and its value to a new hasher of the dictionary's own type, and the
numbers are combined as those of any dictionary are. The hash of a set hashes its elements with
the library's hasher, whatever its own is.
:::

```pins
MojoGrimoire.Parse.anyHasher 4279193482157955984

MojoGrimoire.Parse.hasherSource 13643845763984021609

MojoGrimoire.Parse.hasherDecl 781792090131496284

MojoGrimoire.Parse.hashable 15006044005026103785

MojoGrimoire.Parse.hashParts 17485771932881496681

MojoGrimoire.Parse.hashSource 17206113239087855397

MojoGrimoire.Parse.hashedTy 8107651980334339394

MojoGrimoire.Parse.hashBuilderSource 11648598832613012195

MojoGrimoire.Parse.hashBuilderDecl 15504237355592284402

MojoGrimoire.Parse.namedHasher 8600924137175255466

MojoGrimoire.Parse.hasherOf? 16192493472356828012

MojoGrimoire.Parse.ownHashSource 16451925078329666797

MojoGrimoire.Parse.ownHashName 12209031850979059451

MojoGrimoire.Parse.ownTableSource 5626415726815381523

MojoGrimoire.Parse.ownPairSource 1687590847101224627

MojoGrimoire.Parse.hashBuilderText 13569283718778432842

MojoGrimoire.Parse.builderText 16136046607201210406

MojoGrimoire.Parse.heldHashable 11510038290981000131

```
