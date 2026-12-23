import VersoManual
import MojoGrimoire.Comptime.Expand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking and running compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.writtenByFields MojoGrimoire.Comptime.lackingWhere
*Rule: the error of a use whose condition fails.* A method, an operator or a
subscript that a type lacks only because a condition does not hold is
`violatedConstraint`, or `unprovenConstraint` where the condition is not known.
So is printing a struct with parameters that is `Writable` and has a field that
is not. Where a function or a type asks for the trait, the error is that of any
type without it.
:::

:::readable MojoGrimoire.Comptime.hidesDefault
*Definition: a default beside another result.* A struct may have a method for the
same calls as a default of its trait, but with another result. This
specification does not cover calls of such a method.
:::

:::readable MojoGrimoire.Comptime.withStrings MojoGrimoire.Comptime.checkDeclared MojoGrimoire.Comptime.usedMark MojoGrimoire.Comptime.expand
*Rule: programs with compile-time code.* A program is valid when every
declaration is valid for all values of its parameters, no computation at compile
time fails in reached code, and each claim and each `comptime assert` that is
reached holds. All errors of the first kind come before the others. Such a
program runs as the program does that expansion gives, which has no
compile-time code.
:::

```pins
MojoGrimoire.Comptime.withStrings 14907253813209203538

MojoGrimoire.Comptime.checkDeclared 10414983778841713941

MojoGrimoire.Comptime.expand 5937487649271454907

MojoGrimoire.Comptime.usedMark 12832077460282324239

MojoGrimoire.Comptime.writtenByFields 16398501932247684334

MojoGrimoire.Comptime.lackingWhere 16287916202285805945

MojoGrimoire.Comptime.hidesDefault 34080716154646095
```
