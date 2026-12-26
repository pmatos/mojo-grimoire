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

:::readable MojoGrimoire.Parse.destroyingDictMethods MojoGrimoire.Core.FunDecl.inLists MojoGrimoire.Parse.entryDecl MojoGrimoire.Parse.dictParts MojoGrimoire.Parse.dictDecl
*Definition: the declaration of `Dict[K, V]`.* It has the members of the
section above, and those that copy, compare or write the pairs only when
its keys and values can be copied, compared or written. What may destroy a key or
a value, such as `clear`, `pop` or `d[k] = v`, it has only when both are `Deinitable`. It is never copied
implicitly. The types of its pairs, of what its methods give and of the errors that they
raise are declared with it. A subscript in the origin of a method's result is one of its list of pairs. Whatever it holds, it is `Sized`, `Boolable`, `Defaultable` and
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
implicitly. A set literal of $`n` elements calls a function that takes them.
:::

:::readable MojoGrimoire.Parse.heldCountName MojoGrimoire.Parse.counterParts MojoGrimoire.Parse.countedDecl MojoGrimoire.Parse.counterDecl MojoGrimoire.Parse.counterLiteralDecl
*Definition: the declaration of `Counter[K]`.* It has the members of `Dict[K, Int]`, except where a counter has
its own of the same name. The error of a missing key is an `Error` with the text that a
dictionary's has. The keys must be copied. `CountTuple[K]`, a key with its count, is declared with
it. A counter of $`n` keys given one by one calls a function that takes them.
:::

:::readable MojoGrimoire.Parse.containsDecl
*Definition: a search.* `x in xs` on a list, an array or a tuple calls a
function that compares $`x` with the elements. Of a tuple, those of the type
of $`x` count.
:::

:::readable MojoGrimoire.Parse.dictTypes? MojoGrimoire.Parse.counterKey?
*Definition: the types that a dictionary holds.* A type of dictionaries names the type of its keys and that of
its values, and so does a type of counters that of its keys: the types of the first two fields of its pairs.
:::

```pins
MojoGrimoire.Parse.keyTy 14265593682279689883

MojoGrimoire.Parse.entryDecl 5758330562785470242

MojoGrimoire.Parse.dictParts 4328249073108693294

MojoGrimoire.Parse.dictDecl 16365235755641982346

MojoGrimoire.Parse.setDecl 2363173468613333693

MojoGrimoire.Parse.setLiteralDecl 10361706525462959135

MojoGrimoire.Parse.containsDecl 12066350041695859838

MojoGrimoire.Parse.heldCountName 12771404528916944702

MojoGrimoire.Parse.counterParts 13145806054125322305

MojoGrimoire.Parse.countedDecl 7864122418494775641

MojoGrimoire.Parse.counterDecl 4625636579927391500

MojoGrimoire.Parse.counterLiteralDecl 16004587335683755

MojoGrimoire.Parse.keywordDictMethods 15535415926924062819

MojoGrimoire.Parse.keywordDictDecl 14043271502849229713
MojoGrimoire.Parse.destroyingDictMethods 5608623613117842019

MojoGrimoire.Core.FunDecl.inLists 5402055009330876099

MojoGrimoire.Parse.dictTypes? 12027233280921246451

MojoGrimoire.Parse.counterKey? 769670091716018275
```
