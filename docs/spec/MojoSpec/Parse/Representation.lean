import VersoManual
import MojoGrimoire.Parse.Representation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Representations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.structText MojoGrimoire.Parse.reprHead
*Rule: the names of tuples, optional values and structs.* An optional value
is `Optional[T]`. A tuple is `Tuple[T, U]` with the types of its elements, but
inside the name of another type it is `Tuple[<unprintable>, {}]`, and so for a
variant. An owner
is `ArcPointer[T]` or `OwnedPointer[T]`. A character is `Codepoint`. A static tuple is `StaticTuple[T, 3]`, and a list of indices
`IndexList[3, int64]`. Inside another type, their number is written with its
type, `3 : SIMD[DType.int, 1]`. A struct of
the program has its own name, with the values of its parameters if it has any:
`Box[Int]` is `Box[SIMD[DType.int, 1]]`. Two types deep or more, that name
starts with the name of its file, as in `List[List[main.P]]` for a struct `P`
of the file `main.mojo`.
:::

:::readable MojoGrimoire.Parse.tableText MojoGrimoire.Parse.hashBuilderText
*Rule: the names of dictionaries and sets.* A dictionary is `Dict[K, V]` and a set
`Set[T, Hasher=H]`, where `H` is the name of the function that hashes the keys.
Inside the name of another type they are `Dict[K, V, H]` and `Set[T, H]`, where
`H` also says the module that declares it. Two types deep or more, so do `Dict` and
`Set` themselves. The dictionary of a `**k` is `StringDict[V]`, with its module at that depth.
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
MojoGrimoire.Parse.structText 3588341019151328571

MojoGrimoire.Parse.reprHead 5083755999734564691

MojoGrimoire.Parse.reprPlainSource 994987555569418357

MojoGrimoire.Parse.reprErrorSource 14104076043101766696

MojoGrimoire.Parse.reprListSource 2931451704033071916

MojoGrimoire.Parse.reprOptionalSource 11670524263971118703

MojoGrimoire.Parse.reprPartsSource 12601811385039099886

MojoGrimoire.Parse.reprOwnSource 9946395123558087716

MojoGrimoire.Parse.reprSource 8891740685771762305

MojoGrimoire.Parse.reprDecl 2648634728270350728

MojoGrimoire.Parse.representable 8966041879067596518

MojoGrimoire.Parse.unnamedRepr 9422618142121185199

MojoGrimoire.Parse.reprVectorSource 37854401401453033

MojoGrimoire.Parse.reprStaticSource 4459629514084798443

MojoGrimoire.Parse.packHead 15315667468061630206

MojoGrimoire.Parse.reprCasesSource 2464382716465288174

MojoGrimoire.Parse.hashBuilderText 16462957466411959587

MojoGrimoire.Parse.tableText 11849677309812516536

MojoGrimoire.Parse.reprTableSource 16632246050062268892

MojoGrimoire.Parse.reprVariantSource 8962372369459232483

MojoGrimoire.Parse.reprCounterSource 5901452408632408615
```
