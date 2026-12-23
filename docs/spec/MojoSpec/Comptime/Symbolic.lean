import VersoManual
import MojoGrimoire.Comptime.Symbolic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking declarations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.declareChecks MojoGrimoire.Comptime.ordered MojoGrimoire.Comptime.withStrings
*Definition: the order of the errors.* Errors are found in the order of the
file. Those of a constant, of a parameter and of a claim stand where the
declaration does.
:::

:::readable MojoGrimoire.Comptime.unknownParams MojoGrimoire.Comptime.declaredClaims
*Rule: parameters and claims of a declaration.* A parameter in brackets needs a
type or a bound, and a name that no other parameter has (`duplicate`). One
without a default value may not follow one that has one, unless it is given by
name only. Either error is `invalidParameter`. A default value and a claim must be valid for all values of the
parameters. Neither may use an argument of the call (`valueAsType`). In the body, the claims are known to hold.
:::

:::readable MojoGrimoire.Comptime.forgetting MojoGrimoire.Comptime.declaredConstants
*Rule: constants of a declaration.* The type of every constant is checked,
used or not. In a program of several files, a use of a constant reaches what its
value calls, wherever else the constant is used.
:::

:::readable MojoGrimoire.Comptime.Own MojoGrimoire.Comptime.ownSignatures MojoGrimoire.Comptime.plainSignature MojoGrimoire.Comptime.ofSelf MojoGrimoire.Comptime.declared
*Definition: the program that is checked.* Each declaration is checked once,
whether or not anything calls it, with each type parameter as an archetype and
each other parameter as an unknown value. A call sees only the signature of what
it calls, so an error in a body is reported once, where it stands, and never for
a call.
:::

:::readable MojoGrimoire.Comptime.writtenByFields MojoGrimoire.Comptime.lackingWhere
*Rule: the error of a use whose condition fails.* A method, an operator or a
subscript that a type lacks only because a condition does not hold is
`violatedConstraint`, or `unprovenConstraint` where the condition is not known.
So is printing a struct with parameters that is `Writable` and has a field that
is not. Where a function or a type asks for the trait, the error is that of any
type without it.
:::

:::readable MojoGrimoire.Comptime.checkDeclared MojoGrimoire.Comptime.usedMark MojoGrimoire.Comptime.expand
*Rule: programs with compile-time code.* A program is valid when every
declaration is valid for all values of its parameters, no computation at compile
time fails in reached code, and each claim and each `comptime assert` that is
reached holds. All errors of the first kind come before the others. Such a
program runs as the program does that expansion gives, which has no
compile-time code.
:::

```pins
MojoGrimoire.Comptime.declareChecks 695390271135727560

MojoGrimoire.Comptime.ordered 9259780124573370634

MojoGrimoire.Comptime.withStrings 14907253813209203538

MojoGrimoire.Comptime.unknownParams 14809874135695179724

MojoGrimoire.Comptime.declaredClaims 4516767676158613950

MojoGrimoire.Comptime.declaredConstants 10096530892992035157

MojoGrimoire.Comptime.Own 16539944587856765676

MojoGrimoire.Comptime.ownSignatures 4501607806284670426

MojoGrimoire.Comptime.plainSignature 10899265003557190965

MojoGrimoire.Comptime.ofSelf 15603950377487511782

MojoGrimoire.Comptime.declared 3004251484256478070

MojoGrimoire.Comptime.checkDeclared 9474886318826921534

MojoGrimoire.Comptime.expand 4095209227502616456

MojoGrimoire.Comptime.forgetting 118286320386605829

MojoGrimoire.Comptime.usedMark 12832077460282324239

MojoGrimoire.Comptime.writtenByFields 16398501932247684334

MojoGrimoire.Comptime.lackingWhere 16287916202285805945
```
