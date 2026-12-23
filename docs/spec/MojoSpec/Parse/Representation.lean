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
the program has its own name. Two types deep or more, that name starts with
the name of the file, which a program here does not have.
:::

:::readable MojoGrimoire.Parse.reprVectorSource MojoGrimoire.Parse.reprPlainSource MojoGrimoire.Parse.reprErrorSource MojoGrimoire.Parse.reprListSource MojoGrimoire.Parse.reprOptionalSource MojoGrimoire.Parse.reprPartsSource MojoGrimoire.Parse.reprOwnSource
*Rule: `repr`.*

- A number, a `Bool` or a text is written as `{!r}` writes it: `Int(1)`,
  `True`, `'a'`. `None` is `None`.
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
  `write_to` of its own.
:::

:::readable MojoGrimoire.Parse.reprSource MojoGrimoire.Parse.reprDecl MojoGrimoire.Parse.representable MojoGrimoire.Parse.unnamedRepr
*Definition: the declarations of `repr`.* A program declares `repr` once for
each type of a value that it calls it with, and for the types of the parts of
such a value. The value is only read. A value with a part whose type has no
name above has no representation here.
:::

```pins

MojoGrimoire.Parse.structText 1304806301951186733

MojoGrimoire.Parse.reprHead 12235290631816478746

MojoGrimoire.Parse.reprPlainSource 3692819463605970765

MojoGrimoire.Parse.reprErrorSource 14965645529133745113

MojoGrimoire.Parse.reprListSource 20301265357480629

MojoGrimoire.Parse.reprOptionalSource 15646514739403695566

MojoGrimoire.Parse.reprPartsSource 9126646044946360691

MojoGrimoire.Parse.reprOwnSource 8295065147586986361

MojoGrimoire.Parse.reprSource 3069326946524870239

MojoGrimoire.Parse.reprDecl 550304607466425214

MojoGrimoire.Parse.representable 1958869911740258715

MojoGrimoire.Parse.unnamedRepr 3092675624073765789
```
