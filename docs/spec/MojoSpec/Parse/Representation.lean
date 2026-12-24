import VersoManual
import MojoGrimoire.Parse.Representation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Representations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.reprHead
*Definition: the name before the value.* It is the name of the type on its
own, as the section on the declarations of tuple types gives it.
:::

:::readable MojoGrimoire.Parse.reprVectorSource MojoGrimoire.Parse.reprPlainSource MojoGrimoire.Parse.reprStaticSource MojoGrimoire.Parse.reprErrorSource MojoGrimoire.Parse.reprListSource MojoGrimoire.Parse.reprOptionalSource MojoGrimoire.Parse.reprVariantSource MojoGrimoire.Parse.reprPartsSource MojoGrimoire.Parse.reprTableSource MojoGrimoire.Parse.reprOwnSource
*Rule: `repr`.*

- A number, a `Bool` or a text is written as `{!r}` writes it: `Int(1)`,
  `True`, `'a'`. `None` is `None`. So is a `StaticString`, whose type has the
  name `StringSpan[{}, {}]`.
- An error is `Error('x')`, with the representation of its message.
- A list or an array is the name of its type, then `([`, the
  representations of its elements separated by `, `, and `])`.
- A vector is the name of its type, then in parentheses its lanes as they are
  printed: `SIMD[DType.int32, 2](1, 2)`. A type of vectors has its name
  everywhere.
- An optional value is the name of its type, then in parentheses the
  representation of what it holds, or `None`. A variant is written so too, with
  the names of all its types.
- A dictionary is the name of its type, then `({`, each key and its value by
  their representations with `: ` between them, in the order in which the
  dictionary walks them, and `})`. A set has its elements in place of the pairs.
- A tuple is the name of its type, then in parentheses the representations
  of its elements, with a comma after the only one of a tuple of one.
- A struct that declares `Writable` with a method `write_repr_to` is what
  that method writes. Any other is its name, then in parentheses each field
  as its name, `=` and its representation, even when the struct has a
  `write_to` of its own.
:::

:::readable MojoGrimoire.Parse.reprCounterSource
*Rule: `repr` of the other collections.* `repr` of a counter is the name of its type, then in parentheses its pairs
in braces, the greatest count first. A deque and a linked list are represented as a list is, and a `BitSet[n]` by the text that
`print` writes, in parentheses after the name.
:::

:::readable MojoGrimoire.Parse.reprSource MojoGrimoire.Parse.reprDecl MojoGrimoire.Parse.representable MojoGrimoire.Parse.unnamedRepr
*Definition: the declarations of `repr`.* A program declares `repr` once for
each type of a value that it calls it with, and for the types of the parts of
such a value. The value is only read. That of a `StaticString` or a view of a text is that of its text. A value with a part whose type has no
name above has no representation here.
:::

:::readable MojoGrimoire.Parse.packHead
*Definition: the type of a parameter `*xs`.* `repr(xs)` starts with
`VariadicList[T]`, where `T` is the name that `repr` gives the type of an element.
:::

:::readable MojoGrimoire.Parse.reprCasesSource
*Rule: types with cases.* `repr` of a value of an `enum` is the text that
`print` writes, such as `E.a`. That of a `union` has the representations of
what the case holds in the parentheses, such as `U.b(Int(2), 'x')`.
:::

```pins

MojoGrimoire.Parse.reprHead 5083755999734564691

MojoGrimoire.Parse.reprPlainSource 994987555569418357

MojoGrimoire.Parse.reprErrorSource 14104076043101766696

MojoGrimoire.Parse.reprListSource 2931451704033071916

MojoGrimoire.Parse.reprOptionalSource 11670524263971118703

MojoGrimoire.Parse.reprPartsSource 12601811385039099886

MojoGrimoire.Parse.reprOwnSource 9946395123558087716

MojoGrimoire.Parse.reprSource 11385182947747355112

MojoGrimoire.Parse.reprDecl 2648634728270350728

MojoGrimoire.Parse.representable 8966041879067596518

MojoGrimoire.Parse.unnamedRepr 9422618142121185199

MojoGrimoire.Parse.reprVectorSource 37854401401453033

MojoGrimoire.Parse.reprStaticSource 4459629514084798443

MojoGrimoire.Parse.packHead 13443318832944995561

MojoGrimoire.Parse.reprCasesSource 2464382716465288174

MojoGrimoire.Parse.reprTableSource 16632246050062268892

MojoGrimoire.Parse.reprVariantSource 8962372369459232483

MojoGrimoire.Parse.reprCounterSource 5901452408632408615
```
