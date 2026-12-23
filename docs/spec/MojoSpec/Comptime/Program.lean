import VersoManual
import MojoGrimoire.Comptime.Program
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The program that runs: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.reader MojoGrimoire.Comptime.readerFuel
*Definition: expansion.* Expansion reads each part of a program by the rules
of this chapter.
:::

:::readable MojoGrimoire.Comptime.usesComptime
*Definition: programs with compile-time code.* A program has compile-time
code when it declares a constant, a parameter in brackets that is more than a
type with traits as its bounds, a statement of compile time, or a default value
that is computed (`computedDefault`), or when it imports a question about the
build. Any other
program stays as it is.
:::

:::readable MojoGrimoire.Comptime.openedParams MojoGrimoire.Comptime.openedDecls MojoGrimoire.Comptime.withOpened
*Rule: structs without brackets in a signature.* `def f(b: Box)`, where `Box`
has parameters, is a function with parameters of its own, one for each of
`Box`, which only the argument gives.
:::

:::readable MojoGrimoire.Comptime.plainTrait MojoGrimoire.Comptime.withDefaults MojoGrimoire.Comptime.requestExported MojoGrimoire.Comptime.reached
*Definition: the program that runs.* The program that runs holds `main` and
the instances that are reached from it, then each exported function and method
and the instances that are reached from those. A struct has the methods that its traits
give it, besides its own.
:::

```pins
MojoGrimoire.Comptime.reader 7597429976786301951

MojoGrimoire.Comptime.readerFuel 11490941664336606221

MojoGrimoire.Comptime.usesComptime 8356535752687516901

MojoGrimoire.Comptime.openedParams 6259914376215628821

MojoGrimoire.Comptime.openedDecls 7991054143555436664

MojoGrimoire.Comptime.withOpened 12052467870797787606

MojoGrimoire.Comptime.plainTrait 16035422874630850979

MojoGrimoire.Comptime.withDefaults 13093609428976260506

MojoGrimoire.Comptime.reached 14189724033660346401

MojoGrimoire.Comptime.requestExported 3283160401857178151
```
