import VersoManual
import MojoGrimoire.Parse.ComprehensionKinds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a comprehension builds" =>

:::moduleDocs
:::

The value of a comprehension starts empty, and each round adds to it.

:::readable MojoGrimoire.Parse.emptyValue MojoGrimoire.Parse.fills
*Rule: the type expected of a comprehension.* Where a type is expected, the
comprehension builds a value of that type. The type must make a value without
an argument, and must have the method that takes the elements: `append` for
`[e for x in xs]`, `add` for `{e for x in xs}` and `__setitem__` for
`{k: v for x in xs}`. Any type with both will do, one of the program too, and
the brackets do not choose the type. A type without the method is
`missingMethod`. A list has `append` alone, so `{x: x for x in xs}` is
`missingMethod` where a list is expected. Where nothing is expected, the elements give the type, with the origins that they name:
`{w for w in s.split()}` is a `Set[StringSpan[origin_of(s["bytes"])]]`.
:::

:::readable MojoGrimoire.Parse.compType? MojoGrimoire.Parse.compKey? MojoGrimoire.Parse.numberLiteral MojoGrimoire.Parse.textLiteral
*Rule: the type of a comprehension.* Where no type is expected, the brackets
give it: `List[T]`, `Set[T]` or `Dict[K, V]`, of the types that `var y = e`
gives `y` for the element, the key and the value. The elements of a set and the
keys of a dictionary must be ones that a hash table can hold: hashable, equatable
and copyable. Any other is a `typeMismatch`. A literal of a number or a text is
such an error too, as in `{1 for x in xs}` and `{"a": x for x in xs}`, although
`{1}` is a set. A constant of compile time that is declared with a type has that
type, so it may be a key. `True`, a literal as the value and a literal in a
comprehension whose type is expected are not, and neither is `UInt8(1)`.
:::

:::readable MojoGrimoire.Parse.compValues
*Rule: no type for the values of a comprehension.* A comprehension expects no type of its element, its key or its value, whatever type is expected of the whole:
`[.a for i in range(3)]` is `caseWithoutType`.
:::

```pins
MojoGrimoire.Parse.compValues 8059979150656855562

MojoGrimoire.Parse.numberLiteral 12787018383163588885

MojoGrimoire.Parse.emptyValue 15871950166478038684

MojoGrimoire.Parse.fills 3706464385358164482

MojoGrimoire.Parse.textLiteral 10204038599732976955

MojoGrimoire.Parse.compKey? 11320202580960409957

MojoGrimoire.Parse.compType? 10608755925014682458

```
