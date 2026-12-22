import VersoManual
import MojoGrimoire.Check.Printable
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printable types" =>

:::moduleDocs
:::

Which types `print` and `String` can write, nested lists and arrays included.

:::readable MojoGrimoire.Check.printableElem MojoGrimoire.Check.printableIn MojoGrimoire.Check.printable
*Definition: printable types.* A value that `print` or `String` can write is a
number but a `Float4_e2m1fn`, a $`\mathsf{Bool}`, a `String`, an `Error`, the value of a type
parameter bound by `Writable`, or a list or an array of values that
`print` can write, nested ones included. A quoted literal is written as
its text. A user declaration named `Error` does not acquire the built-in
type's ability to print. A handler still receives the built-in type.
A value of a struct can be written when the struct declares `Writable`,
itself or through a trait, and either writes itself or has only fields
that can be written. Declaring `write_to` without `Writable` is not
enough: `print` of such a value is `notPrintable`. A list or an array of
such structs cannot be written in the subset.
:::

:::readable MojoGrimoire.Check.writesItself MojoGrimoire.Check.writeMethod
*Definition: a struct that writes itself.* A struct writes itself with
its own `def write_to(self, mut w: Some[Writer])`, which appends its text
to `w` with `w.write(…)`. A `write_to` that raises, gives a value or takes
`w` otherwise does not fit `Writable`'s: the struct is then written as
`Writable`'s default writes it, with no error. `print` and `String` call
each struct's writer, a method of its own that is either.
:::

:::readable MojoGrimoire.Check.unresolvedPrint
A bound List method such as `xs.index` also leaves the pack unresolved,
giving `typeMismatch` in `print(xs.index)`.
An empty literal in an argument of `print` needs a type. With no type
from the first element, `print([])` and `print([[], [1]])` leave the
argument pack unresolved. In `print([[1], []])` the empty array cannot
have the required length of one. All three give `typeMismatch`.
An empty literal that takes a list type is valid. One that takes
`Int` fails its length constraint at instantiation. In
`print([True, [1, []]])`, the inner literal supplies arguments to a
`Bool` initializer and gives `noMatchingInit`. An unresolved argument
in the same call takes precedence over that initializer and over copies.
:::

```pins
MojoGrimoire.Check.unresolvedPrint 14522428701039557181

MojoGrimoire.Check.printable 394578785866903474

MojoGrimoire.Check.printableElem 915412011132501538

MojoGrimoire.Check.printableIn 9577533581480094265

MojoGrimoire.Check.writesItself 17223873084662702803

MojoGrimoire.Check.writeMethod 18141559949618696389
```
