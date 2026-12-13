import VersoManual
import MojoGrimoire.Check.Printable
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printable types" =>

:::moduleDocs
:::

Which types `print` can write, nested lists and arrays included.

:::readable MojoGrimoire.Check.printable
*Definition: printable types.* A value that `print` can write is an
$`\mathsf{Int}`, a $`\mathsf{Bool}`, or a list or an array of values that
`print` can write, nested ones included. A string literal is written as it
is, and no other type has a text that `print` writes.
:::

:::readable MojoGrimoire.Check.unresolvedPrint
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
MojoGrimoire.Check.unresolvedPrint 7473814566411945514

MojoGrimoire.Check.printable 15239193483355659035
```
