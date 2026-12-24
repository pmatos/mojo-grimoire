import VersoManual
import MojoGrimoire.Comptime.Symbolic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking declarations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.addError MojoGrimoire.Comptime.declareChecks MojoGrimoire.Comptime.ordered
*Definition: the order of the errors.* Errors are found in the order of the
file. Those of a constant, of a parameter and of a claim stand where the
declaration does.
:::

:::readable MojoGrimoire.Comptime.unknownParams MojoGrimoire.Comptime.declaredClaims
*Rule: parameters and claims of a declaration.* A parameter in brackets needs a
type or a bound, and a name that no other parameter has (`duplicate`). One
without a default value may not follow one that has one, unless it is given by
name only. Either error is `invalidParameter`. A default value and a claim must be valid for all values of the
parameters. Neither may use an argument of the call (`valueAsType`). A
parameter of the type `SIMDLength` stands as an unknown number. In the body, the claims are known to hold.
:::

:::readable MojoGrimoire.Comptime.forgetting MojoGrimoire.Comptime.declaredConstants MojoGrimoire.Comptime.declaredPromises MojoGrimoire.Comptime.destroyed
*Rule: constants of a declaration.* The type of every constant is checked,
used or not. A struct with a trait must have each constant that the trait
promises without a value, of the type that it promises, or it is
`traitConformance`. A field whose type is a parameter, or a list or an array of
it, needs a bound that says how
to destroy it, such as `Deinitable`. In a program of several files, a use of a
constant reaches what its value calls, wherever else the constant is used.
:::

:::readable MojoGrimoire.Comptime.plainSignature MojoGrimoire.Comptime.ofSelf MojoGrimoire.Comptime.declareOwn MojoGrimoire.Comptime.withInits MojoGrimoire.Comptime.declared
*Definition: the program that is checked.* Each declaration is checked once,
whether or not anything calls it, with each type parameter as an archetype and
each other parameter as an unknown value. A call sees only the signature of what
it calls, so an error in a body is reported once, where it stands, and never for
a call. An initializer with parameters in brackets is checked in the same way. One
that repeats another, or the one that `@fieldwise_init` gives, is `duplicate`.
:::

```pins
MojoGrimoire.Comptime.addError 14881037303580076214

MojoGrimoire.Comptime.declareChecks 695390271135727560

MojoGrimoire.Comptime.ordered 9259780124573370634

MojoGrimoire.Comptime.unknownParams 15254049583397191219

MojoGrimoire.Comptime.declaredClaims 3901373190655325335

MojoGrimoire.Comptime.declaredConstants 10096530892992035157

MojoGrimoire.Comptime.declaredPromises 6434970970838816744

MojoGrimoire.Comptime.plainSignature 10899265003557190965

MojoGrimoire.Comptime.ofSelf 15603950377487511782

MojoGrimoire.Comptime.declared 7783471843484903846

MojoGrimoire.Comptime.destroyed 5496168256922207443

MojoGrimoire.Comptime.forgetting 118286320386605829

MojoGrimoire.Comptime.declareOwn 15308974688058184696

MojoGrimoire.Comptime.withInits 11386474055318177060
```
