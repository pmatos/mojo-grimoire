import VersoManual
import MojoGrimoire.Comptime.Symbolic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking declarations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.ordered MojoGrimoire.Comptime.withStrings MojoGrimoire.Comptime.lateOrder
*Definition: the order of the errors.* Errors are found in the order of the file.
Those of the default values of a trait's method stand with the method:
they are found where something first uses it, and otherwise after the errors of
all functions and of what each struct holds.
A constant to which a trait gives a value has its error among the members of
the trait, where it stands.
A variable that is moved away through a reference to it is found after all errors
of types. A variable that has no value where it is used, and a path without a `return`, are
found last: first in the closures, the last one made first, then in
the functions and the methods, and then in the plain functions inside others.
:::

:::readable MojoGrimoire.Comptime.closureOf? MojoGrimoire.Comptime.withMovable MojoGrimoire.Comptime.closureError
*Rule: a closure keeps its captures.* The body may not move a `var` capture away
for good: the closure would be left without it. It is `uninitializedUse` where the
body uses it after that, and else `uninitializedAtExit`. This specification does
not say what it means for a body to change a variable that it captures by `var`.
:::

:::readable MojoGrimoire.Comptime.Own MojoGrimoire.Comptime.ownSignatures MojoGrimoire.Comptime.plainSignature MojoGrimoire.Comptime.ofSelf MojoGrimoire.Comptime.declared
*Definition: the program that is checked.* Each declaration is checked once,
whether or not anything calls it, with each type parameter as an archetype and
each other parameter as an unknown value. A call sees only the signature of what
it calls, so an error in a body is reported once, where it stands, and never for
a call.
:::

:::readable MojoGrimoire.Comptime.checkDeclared MojoGrimoire.Comptime.expand
*Rule: programs with compile-time code.* A program is valid when every
declaration is valid for all values of its parameters, no computation at compile
time fails in reached code, and each claim and each `comptime assert` that is
reached holds. All errors of the first kind come before the others. Such a
program runs as the program does that expansion gives, which has no
compile-time code.
:::

```pins
MojoGrimoire.Comptime.ordered 9259780124573370634

MojoGrimoire.Comptime.withStrings 17695309885062924607

MojoGrimoire.Comptime.Own 13746514105256447661

MojoGrimoire.Comptime.ownSignatures 4501607806284670426

MojoGrimoire.Comptime.plainSignature 10899265003557190965

MojoGrimoire.Comptime.ofSelf 15603950377487511782

MojoGrimoire.Comptime.declared 13454876189982930139

MojoGrimoire.Comptime.checkDeclared 9502923981208333990

MojoGrimoire.Comptime.expand 17709519604320881024

MojoGrimoire.Comptime.lateOrder 8986609175839799292

MojoGrimoire.Comptime.closureOf? 1192494013235661394

MojoGrimoire.Comptime.withMovable 15140752837116723855

MojoGrimoire.Comptime.closureError 14480683990864750456
```
