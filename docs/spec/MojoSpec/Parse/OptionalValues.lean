import VersoManual
import MojoGrimoire.Parse.OptionalValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Optional values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.inferWrapped
*Rule: where an optional value is expected.* The value of a typed variable,
an assignment, an argument, a `return`, a field, and an element of a typed
literal become optional ones when the type expected there is `Optional[T]`. What stands in
braces does not: `{x}` calls the initializer.
:::

:::readable MojoGrimoire.Parse.optionalCreation
*Rule: a construction.* `Optional[T](x)` holds $`x`, converted to $`T` as an
argument is. `Optional[T]()`, `Optional[T](None)` and `Optional[T](NoneType())` are empty, and
`Optional[T](o)` of an `Optional[T]` is $`o` itself. `Optional[T](value=x)` holds $`x` too, and no `Optional[T]` is a value
that it can hold, so `Optional[T](value=o)` is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.libraryInit
*Rule: an empty dictionary.* `Dict[K, V]()` calls the initializer that the type declares.
:::

:::readable MojoGrimoire.Parse.bareOptional MojoGrimoire.Parse.optionalConversion MojoGrimoire.Parse.atomicConversion
*Rule: a type found from the value.* `Optional(x)`, and a variable declared
with the type `Optional` alone, hold a value of the type that $`x` has with
nothing expected of it. So does `Atomic(x)`, in a file that imports `Atomic`.
:::

:::readable MojoGrimoire.Parse.atomicOperation
*Rule: an operation named by the bare type.* `Atomic.load(p)` is `Atomic[T].load(p)`, where
$`T` is the type of the number behind the pointer $`p`, or of the value of the `Atomic` that
is given in its place.
:::

:::readable MojoGrimoire.Parse.emptyTest MojoGrimoire.Parse.isNone MojoGrimoire.Parse.noneTest MojoGrimoire.Parse.sameValue MojoGrimoire.Parse.identity
*Rule: tests for `None`.* `o is None`, `o == None` and `None == o` hold when
$`o` is empty, and `o is not None`, `o != None` and `None != o` when it is
full. This needs no comparison of what $`o` holds. `None is o` is rejected:
`is` belongs to the optional value on its left. Between two shared owners, `a is b`
holds when both own the same value.
:::

:::readable MojoGrimoire.Parse.besideOptional MojoGrimoire.Parse.optionalComparison
*Rule: `==` and `!=`.* An optional value compares with another of its type, or
with a value of the type that it holds, which becomes optional first. When what they
hold has no comparison, neither have they, and it is unproven where it has the type of a type parameter. A struct whose own method compares
it with an optional value uses that method.
:::

:::readable MojoGrimoire.Parse.eitherOptional
*Rule: `or` and `and`.* Between an `Optional[T]` and a value whose own type is $`T`, on either side,
the result is an `Optional[T]`: one of the two, where the plain value is held in an
optional one. So for an empty $`o` of the type `Optional[Int]`, `o or 77` holds 77 and `(o or 77).value()` is a
number. A plain value on the left is tested as itself: `0 or o` is $`o`, and `0 and o` holds 0. On the right it is
worked out and held only when it is the result. A value of any other type, as `2.5` here,
gives a `Bool`.
:::

:::readable MojoGrimoire.Parse.mergedOptionals
*Rule: elements of an untyped literal.* In a list literal of which no type is expected,
one element that is an `Optional[T]` makes `None` and the values of the type
$`T` beside it optional ones of that type.
:::

```pins
MojoGrimoire.Parse.sameValue 11273778020656137154

MojoGrimoire.Parse.inferWrapped 16612242955954037358

MojoGrimoire.Parse.optionalCreation 16755277628988615595

MojoGrimoire.Parse.bareOptional 17511888990531132424

MojoGrimoire.Parse.optionalConversion 16521380132429500664

MojoGrimoire.Parse.emptyTest 12937268904052115012

MojoGrimoire.Parse.isNone 3707608648094452268

MojoGrimoire.Parse.noneTest 7726172908097340965

MojoGrimoire.Parse.identity 16146999895527559348


MojoGrimoire.Parse.besideOptional 1975024986085939525

MojoGrimoire.Parse.optionalComparison 17895286136166323356

MojoGrimoire.Parse.eitherOptional 3896752477166488888

MojoGrimoire.Parse.mergedOptionals 8812449621984855420

MojoGrimoire.Parse.libraryInit 6127289340911395187

MojoGrimoire.Parse.atomicConversion 1914860747532478170

MojoGrimoire.Parse.atomicOperation 5522069580486969220
```
