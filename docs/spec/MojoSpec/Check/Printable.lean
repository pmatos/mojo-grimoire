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

```pins
MojoGrimoire.Check.printable 15239193483355659035
```
