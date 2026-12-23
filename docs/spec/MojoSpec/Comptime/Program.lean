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

:::readable MojoGrimoire.Comptime.takesSome MojoGrimoire.Comptime.usesComptime
*Definition: programs with compile-time code.* A program has compile-time
code when it declares a constant, a parameter in brackets that is more than a
type with traits as its bounds, a type parameter of a method, an
argument declared `Some[K]`, a statement of compile time, or a default value
that is computed (`computedDefault`). So does one with a trait that has a default
method, an initializer or a method whose types hold a part of `Self`, and one
where two traits of a type have a method of one name. Any other program stays as
it is.
:::

:::readable MojoGrimoire.Comptime.openedParams MojoGrimoire.Comptime.openedDecls MojoGrimoire.Comptime.withOpened
*Rule: parameters that a signature leaves out.* `def f(b: Box)`, where `Box`
has parameters, is a function with parameters of its own, one for each of
`Box`, which only the argument gives. So is `def f(x: Some[K])`, with one type
parameter that `K` bounds. No call can give such a parameter in brackets.
:::

:::readable MojoGrimoire.Comptime.withNamedTraits MojoGrimoire.Comptime.plainTrait MojoGrimoire.Comptime.reached
*Definition: the program that runs.* The program that runs holds `main` and
the instances that are reached from it. A struct has the methods that its traits
give it, besides its own (`withDefaults`).
:::

```pins
MojoGrimoire.Comptime.reader 7597429976786301951

MojoGrimoire.Comptime.readerFuel 11490941664336606221

MojoGrimoire.Comptime.takesSome 9081133294777348782

MojoGrimoire.Comptime.usesComptime 9930559459308004904

MojoGrimoire.Comptime.openedParams 17595254867377499391

MojoGrimoire.Comptime.openedDecls 7991054143555436664

MojoGrimoire.Comptime.withOpened 7705889926425360763

MojoGrimoire.Comptime.plainTrait 6120905985258179720

MojoGrimoire.Comptime.reached 7189884863346719004

MojoGrimoire.Comptime.withNamedTraits 14850541116698665283
```
