import VersoManual
import MojoGrimoire.Parse.DictTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of dictionaries and sets" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.keyTy
*Rule: the types of keys.* A key of a dictionary or an element of a set has a hash and can be compared for
equality.
:::

:::readable MojoGrimoire.Core.FunDecl.inLists MojoGrimoire.Parse.entryDecl MojoGrimoire.Parse.dictParts MojoGrimoire.Parse.dictDecl
*Definition: the declaration of `Dict[K, V]`.* It has the members of the
section above, and those that copy, compare or write the pairs only when
its keys and values can be copied, compared or written. What may destroy a key or
a value, such as `clear`, `pop` or `d[k] = v`, it has only when both are `Deinitable`. It conforms to `Hashable` when its values do. It is never copied
implicitly. The types of its pairs, of what its methods give and of the errors that they
raise are declared with it, and name the origins that $`K` and $`V` do. A subscript in the origin of a method's result is one of its list of pairs. Whatever it holds, it is `Sized`, `Boolable`, `Defaultable` and
`Iterable`.
:::

:::readable MojoGrimoire.Parse.keywordDictMethods MojoGrimoire.Parse.keywordDictDecl
*Definition: the declaration of `StringDict[V]`.* It has the members of `Dict[String, V]` that
the section above gives to it, and its own way to hash a key.
:::

:::readable MojoGrimoire.Parse.setDecl MojoGrimoire.Parse.setLiteralDecl
*Definition: the declaration of `Set[T]`.* It has the members that the
section above gives to every set, but `add` and `clear` only when its elements
are `Deinitable`, and those that take another set only when they can be
copied too. Such a set can be copied, compared and hashed,
and one whose elements can be written is written. It is never copied
implicitly. Elements of an open type, as in `def f(s: Set)`, are not known to be copied: this set has no
operators and no hash. A set literal of $`n` elements calls a function that takes them, and has the hasher that the
expected type names.
:::

:::readable MojoGrimoire.Parse.heldCountName MojoGrimoire.Parse.counterParts MojoGrimoire.Parse.countedDecl MojoGrimoire.Parse.counterDecl MojoGrimoire.Parse.counterLiteralDecl
*Definition: the declaration of `Counter[K]`.* It has the members of `Dict[K, Int]`, except where a counter has
its own of the same name. The error of a missing key is an `Error` with the text that a
dictionary's has. The keys must be copied. `CountTuple[K]`, a key with its count, is declared with
it. A counter of $`n` keys given one by one calls a function that takes them.
:::

:::readable MojoGrimoire.Parse.hashedBy MojoGrimoire.Parse.tableBuilders
*Definition: a table that names its hasher.* A `Dict`, a `Set` or a `Counter` with
`DefaultHashBuilder[H]` is the table without it, where each hash of a key, and of an entry, is one that
$`H` gives. A literal of a table where such a type is expected names the same hasher. Keys that are views or hold them have the same hash whatever their origins are.
:::

:::readable MojoGrimoire.Parse.containsDecl
*Definition: a search.* `x in xs` on a list, an array or a tuple calls a
function that compares $`x` with the elements. Of a tuple, those of the type
of $`x` count, where the origins in the types do not matter: a view equals any view that shows the same.
:::

:::readable MojoGrimoire.Parse.dictTypes? MojoGrimoire.Parse.counterKey?
*Definition: the types that a dictionary holds.* A type of dictionaries names the type of its keys and that of
its values, and so does a type of counters that of its keys: the types of the first two fields of its pairs,
with the origins that the type of the dictionary names.
:::

```pins
MojoGrimoire.Parse.keyTy 14265593682279689883

MojoGrimoire.Parse.entryDecl 16188681207847670983

MojoGrimoire.Parse.dictParts 15419832536421014390

MojoGrimoire.Parse.dictDecl 2756297404247966486

MojoGrimoire.Parse.setDecl 7852462641203826787

MojoGrimoire.Parse.setLiteralDecl 12641107372294091118

MojoGrimoire.Parse.containsDecl 9879979626699197948

MojoGrimoire.Parse.heldCountName 12771404528916944702

MojoGrimoire.Parse.counterParts 13145806054125322305

MojoGrimoire.Parse.countedDecl 7864122418494775641

MojoGrimoire.Parse.counterDecl 4625636579927391500

MojoGrimoire.Parse.counterLiteralDecl 2777110831978280120

MojoGrimoire.Parse.keywordDictMethods 15535415926924062819

MojoGrimoire.Parse.keywordDictDecl 14043271502849229713

MojoGrimoire.Core.FunDecl.inLists 5534236292643008309

MojoGrimoire.Parse.dictTypes? 5267796603879030462

MojoGrimoire.Parse.counterKey? 769670091716018275

MojoGrimoire.Parse.hashedBy 8710691154394582448

MojoGrimoire.Parse.tableBuilders 10865218857645076737
```
