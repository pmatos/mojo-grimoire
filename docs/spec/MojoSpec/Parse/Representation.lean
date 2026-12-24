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
inside the name of another type it is `Tuple[<unprintable>, {}]`. A struct of
the program has its own name, with the values of its parameters if it has any:
`Box[Int]` is `Box[SIMD[DType.int, 1]]`. Two types deep or more, that name
starts with the name of its file, as in `List[List[main.P]]` for a struct `P`
of the file `main.mojo`.
:::

:::readable MojoGrimoire.Parse.reprBody MojoGrimoire.Parse.writeTexts MojoGrimoire.Parse.reprRowSource MojoGrimoire.Parse.reprOptionalSource MojoGrimoire.Parse.reprPartsSource MojoGrimoire.Parse.headPieces MojoGrimoire.Parse.reprWriterSource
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
  representation of what it holds, or `None`.
- A tuple is the name of its type, then in parentheses the representations
  of its elements, with a comma after the only one of a tuple of one.
- A struct that declares `Writable` with a method `write_repr_to` is what
  that method writes. Any other is its name, then in parentheses each field
  as its name, `=` and its representation, even when the struct has a
  `write_to` of its own. A field that cannot be written makes that
  `violatedConstraint`, once a function that the program runs needs it.

A writer gets such a text in pieces. The name of a type that has others in it is
one piece for each part, and an empty piece stands on either side of its
arguments. For the elements of a list or an array a `String` is none, as when
they are printed.
:::

:::readable MojoGrimoire.Parse.reprSource MojoGrimoire.Parse.reprDecl MojoGrimoire.Parse.representable MojoGrimoire.Parse.unnamedRepr
*Definition: the declarations of `repr`.* `repr(x)` writes to a new `String`. What
writes is a function of its own, which `x.write_repr_to(w)` calls too, and
`format` for a field with `!r`. A program declares both once for
each type of a value that it needs them for, and the second for the types of the
parts of such a value. The value is only read. A value with a part whose type has no
name above has no representation here.
:::

```pins
MojoGrimoire.Parse.structText 9538877472698534004

MojoGrimoire.Parse.reprHead 5083755999734564691

MojoGrimoire.Parse.reprOptionalSource 14036677732055320060

MojoGrimoire.Parse.reprPartsSource 11034237139576233084

MojoGrimoire.Parse.reprSource 9888651788516257516

MojoGrimoire.Parse.reprDecl 6239063345037525013

MojoGrimoire.Parse.representable 17847841196672347289

MojoGrimoire.Parse.unnamedRepr 9422618142121185199

MojoGrimoire.Parse.reprBody 296416153133533420

MojoGrimoire.Parse.writeTexts 12108440185244297015

MojoGrimoire.Parse.reprRowSource 13767195259695463526

MojoGrimoire.Parse.headPieces 13398218159709290878

MojoGrimoire.Parse.reprWriterSource 3513305815922354477
```
