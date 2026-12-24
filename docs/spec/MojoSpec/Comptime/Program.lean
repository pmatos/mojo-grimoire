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

:::readable MojoGrimoire.Comptime.takesSome MojoGrimoire.Comptime.isStaticMethod MojoGrimoire.Comptime.usesComptime
*Definition: programs with compile-time code.* A program has compile-time
code when it declares a constant, a parameter in brackets that is more than a
type with traits as its bounds, a type parameter of a static method, an
argument declared `Some[K]`, or a statement of compile time, or when it imports
a question about the build. Any other program stays as it is.
:::

:::readable MojoGrimoire.Comptime.withLiteralTexts
*Definition: a parameter that is a literal.* A parameter `s: StringLiteral` in
brackets takes a string literal. Inside, it is used as a `StaticString` is.
:::

:::readable MojoGrimoire.Comptime.openedParams MojoGrimoire.Comptime.openedDecls MojoGrimoire.Comptime.withOpened
*Rule: parameters that a signature leaves out.* `def f(b: Box)`, where `Box`
has parameters, is a function with parameters of its own, one for each of
`Box`, which only the argument gives. So is `def f(x: Some[K])`, with one type
parameter that `K` bounds. No call can give such a parameter in brackets.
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

MojoGrimoire.Comptime.takesSome 9081133294777348782

MojoGrimoire.Comptime.isStaticMethod 18039963293428795434

MojoGrimoire.Comptime.usesComptime 14576884289343984345

MojoGrimoire.Comptime.openedParams 16511776607644890313

MojoGrimoire.Comptime.openedDecls 7991054143555436664

MojoGrimoire.Comptime.withOpened 7705889926425360763

MojoGrimoire.Comptime.plainTrait 16035422874630850979

MojoGrimoire.Comptime.withDefaults 10610853811171309571

MojoGrimoire.Comptime.reached 3683011106456992640

MojoGrimoire.Comptime.requestExported 3283160401857178151
```
