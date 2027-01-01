import VersoManual
import MojoGrimoire.Comptime.StructBrackets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters with a name of the struct's" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.withStructBrackets
*Rule: a parameter of a method with the name of one of the struct's.* A struct cannot declare such a method, but
an extension can. In the method the name means its own parameter. A call gives it by its place in the
brackets, never by its name. When a call does not give it, it is the argument of the struct with that name, whatever its
default value and the other arguments are.
:::

```pins

MojoGrimoire.Comptime.withStructBrackets 16448484744838407362

```
