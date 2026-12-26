import VersoManual
import MojoGrimoire.Parse.Representation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Representations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.reprHead
*Definition: the head of a representation.* It is the name of the type, as the
section on the declarations of tuple types gives it.
:::

:::readable MojoGrimoire.Parse.reprBody MojoGrimoire.Parse.writeTexts MojoGrimoire.Parse.reprRowSource MojoGrimoire.Parse.reprOptionalSource MojoGrimoire.Parse.reprVariantSource MojoGrimoire.Parse.reprTableSource MojoGrimoire.Parse.reprPartsSource MojoGrimoire.Parse.headPieces MojoGrimoire.Parse.reprWriterSource
*Rule: `repr`.*

- A number, a `Bool` or a text is written as `{!r}` writes it: `Int(1)`,
  `True`, `'a'`. `None` is `None`. So is a `StaticString`, whose type has the
  name `StringSpan[{}, {}]`.
- An error is `Error('x')`, with the representation of its message.
- A list or an array is the name of its type, then `([`, the
  representations of its elements separated by `, `, and `])`. A view is written so
  too.
- A view of a text is written as its text.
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
  `write_to` of its own. A field that cannot be written makes that
  `violatedConstraint`, once a function that the program runs needs it.

A writer gets such a text in pieces. The name of a type that has others in it is
one piece for each part, and an empty piece stands on either side of its
arguments, or on either side of the first one when a number or a word such as `Hasher`
follows it. An empty piece also stands on either side of the elements of a tuple and of a static tuple, inside the
parentheses. For the elements of a list, an array or a set a `String` is none, as when
they are printed.
:::

:::readable MojoGrimoire.Parse.reprCounterSource
*Rule: `repr` of the other collections.* `repr` of a counter is the name of its type, then in parentheses its pairs
in braces, the greatest count first. A deque and a linked list are represented as a list is, and a `BitSet[n]` by the text that
`print` writes, in parentheses after the name.
:::

:::readable MojoGrimoire.Parse.reprSource MojoGrimoire.Parse.reprText MojoGrimoire.Parse.reprDecl MojoGrimoire.Parse.representable MojoGrimoire.Parse.unnamedRepr
*Definition: the declarations of `repr`.* `repr(x)` writes to a new `String`. What
writes is a function of its own, which `x.write_repr_to(w)` calls too, and
`format` for a field with `!r`. A program declares both once for
each type of a value that it needs them for, and the second for the types of the
parts of such a value. The value is only read. That of a `StaticString` or a view of a text is that of its text. A value with a part whose type has no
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

MojoGrimoire.Parse.reprOptionalSource 5202298635905287148

MojoGrimoire.Parse.reprPartsSource 6439379013287290516

MojoGrimoire.Parse.reprSource 9888651788516257516

MojoGrimoire.Parse.reprDecl 14903169848944259372

MojoGrimoire.Parse.representable 16831266456025674546

MojoGrimoire.Parse.unnamedRepr 9422618142121185199

MojoGrimoire.Parse.reprBody 296416153133533420

MojoGrimoire.Parse.writeTexts 17698053063746576333

MojoGrimoire.Parse.reprRowSource 4042749113359313855

MojoGrimoire.Parse.headPieces 14916476825931776418

MojoGrimoire.Parse.reprWriterSource 11227244528565883831

MojoGrimoire.Parse.packHead 15315667468061630206

MojoGrimoire.Parse.reprCasesSource 1840819143072528342

MojoGrimoire.Parse.reprTableSource 9032148616892765006

MojoGrimoire.Parse.reprVariantSource 15571227800382290895

MojoGrimoire.Parse.reprCounterSource 11520284656010430523

MojoGrimoire.Parse.reprText 14070590998129605233
```
