import VersoManual
import MojoGrimoire.Comptime.Expand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Programs without compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.withStrings MojoGrimoire.Comptime.checkDeclared MojoGrimoire.Comptime.expand
*Rule: programs with compile-time code.* A program is valid when every
declaration is valid for all values of its parameters, no computation at compile
time fails in reached code, and each claim and each `comptime assert` that is
reached holds. All errors of the first kind come before the others. Such a
program runs as the program does that expansion gives, which has no
compile-time code. A struct with an `@implicit` initializer that has parameters
in brackets is outside this semantics.
:::

```pins
MojoGrimoire.Comptime.withStrings 17695309885062924607

MojoGrimoire.Comptime.checkDeclared 614082195418167239

MojoGrimoire.Comptime.expand 10932118941500683368
```
