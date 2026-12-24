import VersoManual
import MojoGrimoire.Comptime.Symbolic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking declarations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.declareChecks MojoGrimoire.Comptime.ordered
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

:::readable MojoGrimoire.Comptime.forgetting MojoGrimoire.Comptime.checkBounded MojoGrimoire.Comptime.declaredConstants
*Rule: constants of a declaration.* The type of every constant is checked,
used or not. One that is bounded by traits, `comptime E: K = Int`, is a type that
has them, or it is `typeMismatch`. In a program of several files, a use of a constant reaches what its
value calls, wherever else the constant is used.
:::

:::readable MojoGrimoire.Comptime.ownSignatures MojoGrimoire.Comptime.ofSelf MojoGrimoire.Comptime.declared
*Definition: the program that is checked.* Each declaration is checked once,
whether or not anything calls it, with each type parameter as an archetype and
each other parameter as an unknown value. A call sees only the signature of what
it calls, so an error in a body is reported once, where it stands, and never for
a call. The body of a default method is checked once too, where the trait stands,
with `Self` as a type of which only the trait is known.
:::

```pins
MojoGrimoire.Comptime.unknownParams 2637496715501827972

MojoGrimoire.Comptime.declareChecks 695390271135727560

MojoGrimoire.Comptime.ordered 9259780124573370634

MojoGrimoire.Comptime.declaredClaims 17584147800690534950

MojoGrimoire.Comptime.declaredConstants 13665415918854231846

MojoGrimoire.Comptime.ownSignatures 4501607806284670426

MojoGrimoire.Comptime.ofSelf 15603950377487511782

MojoGrimoire.Comptime.declared 865744030236362850

MojoGrimoire.Comptime.forgetting 118286320386605829

MojoGrimoire.Comptime.checkBounded 11828399522267241171
```
