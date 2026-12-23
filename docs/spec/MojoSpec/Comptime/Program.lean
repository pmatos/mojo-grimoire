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
type with traits as its bounds, or a statement of compile time. Any other
program stays as it is.
:::

:::readable MojoGrimoire.Comptime.openedParams MojoGrimoire.Comptime.openedDecls MojoGrimoire.Comptime.withOpened
*Rule: structs without brackets in a signature.* `def f(b: Box)`, where `Box`
has parameters, is a function with parameters of its own, one for each of
`Box`, which only the argument gives.
:::

:::readable MojoGrimoire.Comptime.plainTrait MojoGrimoire.Comptime.withDefaults MojoGrimoire.Comptime.reached
*Definition: the program that runs.* The program that runs holds `main` and
the instances that are reached from it. A struct has the methods that its traits
give it, besides its own.
:::

```pins

MojoGrimoire.Comptime.reader 1347957660879611359

MojoGrimoire.Comptime.readerFuel 6418742476820381061

MojoGrimoire.Comptime.usesComptime 4008385227634761372

MojoGrimoire.Comptime.openedParams 17557959803367157827

MojoGrimoire.Comptime.openedDecls 16295627875341801061

MojoGrimoire.Comptime.withOpened 10682072373189210431

MojoGrimoire.Comptime.plainTrait 15623393309232546198

MojoGrimoire.Comptime.withDefaults 7874609358277513871

MojoGrimoire.Comptime.reached 14027892815591484758
```
