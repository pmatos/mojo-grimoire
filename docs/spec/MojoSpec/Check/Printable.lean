import VersoManual
import MojoGrimoire.Check.Printable
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printable types" =>

:::moduleDocs
:::

Which types `print` and `String` can write, nested lists and arrays included.

:::readable MojoGrimoire.Check.printable
*Definition: printable types.* A value that `print` or `String` can write is an
$`\mathsf{Int}`, a $`\mathsf{Bool}`, a `String`, an `Error`, the value of a type
parameter bound by `Writable`, or a list or an array of values that
`print` can write, nested ones included. A quoted literal is written as
its text. A user declaration named `Error` does not acquire the built-in
type's ability to print. A handler still receives the built-in type.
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
MojoGrimoire.Check.unresolvedPrint 10378749132418195672

MojoGrimoire.Check.printable 3485028281342194606
```
