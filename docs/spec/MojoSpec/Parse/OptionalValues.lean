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
literal become optional ones when the type expected there is `Optional[T]`.
:::

:::readable MojoGrimoire.Parse.optionalCreation
*Rule: a construction.* `Optional[T](x)` holds $`x`, converted to $`T` as an
argument is. `Optional[T]()` and `Optional[T](None)` are empty, and
`Optional[T](o)` of an `Optional[T]` is $`o` itself.
:::

:::readable MojoGrimoire.Parse.libraryInit MojoGrimoire.Parse.appliedCreation
*Rule: an empty dictionary.* `Dict[K, V]()` calls the initializer that the
type declares. The arguments of `T(e₁, …, eₙ)` are expected to have the types
of the elements for a type of tuples, the type of what is held for an
`Optional`, and those of the initializer's parameters for a dictionary.
:::

:::readable MojoGrimoire.Parse.bareOptional MojoGrimoire.Parse.optionalConversion
*Rule: a type found from the value.* `Optional(x)`, and a variable declared
with the type `Optional` alone, hold a value of the type that $`x` has with
nothing expected of it.
:::

:::readable MojoGrimoire.Parse.emptyTest MojoGrimoire.Parse.isNone MojoGrimoire.Parse.noneTest MojoGrimoire.Parse.identity MojoGrimoire.Parse.identityCall
*Rule: tests for `None`.* `o is None`, `o == None` and `None == o` hold when
$`o` is empty, and `o is not None`, `o != None` and `None != o` when it is
full. This needs no comparison of what $`o` holds. `None is o` is rejected:
`is` belongs to the optional value on its left.
:::

:::readable MojoGrimoire.Parse.besideOptional MojoGrimoire.Parse.optionalComparison
*Rule: `==` and `!=`.* An optional value compares with another of its type, or
with a value of the type that it holds, which becomes optional first. When what they
hold has no comparison, neither have they. A struct whose own method compares
it with an optional value uses that method.
:::

:::readable MojoGrimoire.Parse.mergedOptionals
*Rule: elements of an untyped literal.* In a list literal of which no type is expected,
one element that is an `Optional[T]` makes `None` and the values of the type
$`T` beside it optional ones of that type.
:::

```pins

MojoGrimoire.Parse.inferWrapped 14540810671131712467

MojoGrimoire.Parse.optionalCreation 17314801712671097102

MojoGrimoire.Parse.bareOptional 9918998581604776108

MojoGrimoire.Parse.optionalConversion 3130574587920892682

MojoGrimoire.Parse.emptyTest 9368771597441075100

MojoGrimoire.Parse.isNone 3327672311108334618

MojoGrimoire.Parse.noneTest 15963198302258286294

MojoGrimoire.Parse.identity 8219435662825827023

MojoGrimoire.Parse.identityCall 16360769829715354275

MojoGrimoire.Parse.besideOptional 16422773069132906706

MojoGrimoire.Parse.optionalComparison 11477857351110369532

MojoGrimoire.Parse.mergedOptionals 17196240795945890329

MojoGrimoire.Parse.libraryInit 1379966635994377890

MojoGrimoire.Parse.appliedCreation 13801334221865429699
```
