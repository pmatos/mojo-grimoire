import VersoManual
import MojoGrimoire.Comptime.Symbolic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking declarations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.addError MojoGrimoire.Comptime.declareChecks MojoGrimoire.Comptime.ordered MojoGrimoire.Comptime.withStrings
*Definition: the order of the errors.* Errors are found in the order of the
file. Those of a constant, of a parameter and of a claim stand where the
declaration does.
:::

:::readable MojoGrimoire.Comptime.unknownParams MojoGrimoire.Comptime.declaredClaims
*Rule: parameters and claims of a declaration.* A parameter in brackets needs a
type or a bound, and a name that no other parameter has (`duplicate`). One
without a default value may not follow one that has one, unless it is given by
name only. A default value and a claim must be valid for all values of the
parameters. In the body, the claims are known to hold.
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

MojoGrimoire.Comptime.addError 1121006459149153239

MojoGrimoire.Comptime.declareChecks 6978167972865501238

MojoGrimoire.Comptime.ordered 18269967715153203042

MojoGrimoire.Comptime.withStrings 9970609833998556694

MojoGrimoire.Comptime.unknownParams 3902516064319878679

MojoGrimoire.Comptime.declaredClaims 13486538685228800169

MojoGrimoire.Comptime.declaredConstants 11546831778536488778

MojoGrimoire.Comptime.declaredPromises 11926951716383947395

MojoGrimoire.Comptime.Own 13746514105256447661

MojoGrimoire.Comptime.ownSignatures 2205895019339675371

MojoGrimoire.Comptime.plainSignature 13153977225682706256

MojoGrimoire.Comptime.ofSelf 16711072889685448948

MojoGrimoire.Comptime.declared 3915678345259399462

MojoGrimoire.Comptime.checkDeclared 5468359588097375174

MojoGrimoire.Comptime.expand 12896376051582416399

MojoGrimoire.Comptime.destroyed 11781953664531141585

MojoGrimoire.Comptime.forgetting 2087571395524102620
```
