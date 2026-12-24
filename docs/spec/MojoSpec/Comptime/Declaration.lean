import VersoManual
import MojoGrimoire.Comptime.Declaration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a declaration is checked for: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.addError MojoGrimoire.Comptime.declareChecks
*Definition: where an error stands.* An error of a parameter or of a claim
stands where the declaration does, and one of a constant where it is first used.
:::

:::readable MojoGrimoire.Comptime.unknownParams MojoGrimoire.Comptime.declaredClaims
*Rule: parameters and claims of a declaration.* A parameter in brackets needs a
type or a bound, and a name that no other parameter has (`duplicate`). One
without a default value may not follow one that has one, unless it is given by
name only. Either error is `invalidParameter`. A default value and a claim must be valid for all values of the
parameters. Neither may use an argument of the call (`valueAsType`). A
parameter of the type `SIMDLength` stands as an unknown number. In the body, the claims are known to hold.
:::

:::readable MojoGrimoire.Comptime.declaredConstants MojoGrimoire.Comptime.declaredPromises MojoGrimoire.Comptime.destroyed
*Rule: constants of a declaration.* The type of every constant is checked,
used or not. A struct with a trait must have each constant that the trait
promises without a value, of the type that it promises, or it is
`traitConformance`. A field whose type is a parameter, or a list or an array of
it, needs a bound that says how
to destroy it, such as `Deinitable`.
:::

```pins
MojoGrimoire.Comptime.addError 14881037303580076214

MojoGrimoire.Comptime.declareChecks 14145706834961638414

MojoGrimoire.Comptime.unknownParams 15254049583397191219

MojoGrimoire.Comptime.declaredClaims 3901373190655325335

MojoGrimoire.Comptime.declaredConstants 7708314168290973961

MojoGrimoire.Comptime.declaredPromises 6434970970838816744

MojoGrimoire.Comptime.destroyed 5496168256922207443
```
