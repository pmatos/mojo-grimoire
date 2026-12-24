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

:::readable MojoGrimoire.Parse.libraryInit
*Rule: an empty dictionary.* `Dict[K, V]()` calls the initializer that the type declares.
:::

:::readable MojoGrimoire.Parse.bareOptional MojoGrimoire.Parse.optionalConversion MojoGrimoire.Parse.atomicConversion
*Rule: a type found from the value.* `Optional(x)`, and a variable declared
with the type `Optional` alone, hold a value of the type that $`x` has with
nothing expected of it. So does `Atomic(x)`, in a file that imports `Atomic`.
:::

:::readable MojoGrimoire.Parse.emptyTest MojoGrimoire.Parse.isNone MojoGrimoire.Parse.noneTest MojoGrimoire.Parse.sameValue MojoGrimoire.Parse.identity MojoGrimoire.Parse.identityCall
*Rule: identity, and tests for `None`.* `a is b` on a struct calls its method
`__is__`, and `a is not b` its method `__isnot__`, which is not derived from the
first. Both borrow the two operands, and give what the method returns.
`o is None`, `o == None` and `None == o` hold when
$`o` is empty, and `o is not None`, `o != None` and `None != o` when it is
full. This needs no comparison of what $`o` holds. `None is o` is rejected:
`is` belongs to the optional value on its left. Between two shared owners, `a is b`
holds when both own the same value.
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
MojoGrimoire.Parse.sameValue 11273778020656137154

MojoGrimoire.Parse.inferWrapped 17306480104824226624

MojoGrimoire.Parse.optionalCreation 18326746642165719115

MojoGrimoire.Parse.bareOptional 7515041167769319560

MojoGrimoire.Parse.optionalConversion 13445593034167137432

MojoGrimoire.Parse.emptyTest 12937268904052115012

MojoGrimoire.Parse.isNone 3707608648094452268

MojoGrimoire.Parse.noneTest 7726172908097340965

MojoGrimoire.Parse.identity 11908258857561634049

MojoGrimoire.Parse.identityCall 18431793398905013055

MojoGrimoire.Parse.besideOptional 1975024986085939525

MojoGrimoire.Parse.optionalComparison 6029173483268922224

MojoGrimoire.Parse.mergedOptionals 8812449621984855420

MojoGrimoire.Parse.libraryInit 765010192496331134

MojoGrimoire.Parse.atomicConversion 1914860747532478170
```
