import VersoManual
import MojoGrimoire.Comptime.StructValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values of structs: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.madeInit MojoGrimoire.Comptime.runsDestructor MojoGrimoire.Comptime.makeCase MojoGrimoire.Comptime.makeStruct MojoGrimoire.Comptime.shownField?
*Definition: values of structs.* A value of a struct at compile time is that
of its fields. To make it, no initializer of the program runs. When it dies, its
destructor runs as that of any other value. A value of an `enum` or a `union` is
made by its case.
:::

```pins
MojoGrimoire.Comptime.madeInit 7272636663410961749

MojoGrimoire.Comptime.runsDestructor 5611597257370822122

MojoGrimoire.Comptime.makeCase 6213704347016544331

MojoGrimoire.Comptime.makeStruct 3160805115183034661

MojoGrimoire.Comptime.shownField? 16134918015088402652
```
