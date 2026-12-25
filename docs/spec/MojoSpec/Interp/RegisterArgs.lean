import VersoManual
import MojoGrimoire.Interp.RegisterArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments in registers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.registerArgs
*Rule: what a `read` parameter names.* A `read` parameter names the place of its argument. When the type is one
that passes in registers, the parameter has a copy of the bits instead, made at the call. A store to
the argument through an address is then not seen in the function. This holds for numbers, pointers, views,
and optional values and tuples of them, and not for a `String`, a list, an array or a struct that does not declare
`RegisterPassable`.

A function that returns a reference, or a value with a pointer in it, may lead back to the argument. Its parameters
name the places of the arguments.
:::

```pins

MojoGrimoire.Interp.registerArgs 2009622433870446611
```
