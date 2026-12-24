import VersoManual
import MojoGrimoire.Comptime.DeclaredParameters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters and constants of a declaration: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.addError MojoGrimoire.Comptime.declareChecks
*Definition: errors outside a body.* The errors of a constant, of a parameter and of
a claim stand where the declaration does.
:::

:::readable MojoGrimoire.Comptime.unknownParams MojoGrimoire.Comptime.declaredClaims
*Rule: parameters and claims of a declaration.* A parameter in brackets needs a
type or a bound, and a name that no other parameter has (`duplicate`). One
without a default value may not follow one that has one, unless it is given by
name only. Either error is `invalidParameter`. A default value and a claim must be valid for all values of the
parameters. Neither may use an argument of the call (`valueAsType`). A
parameter of the type `SIMDLength` stands as an unknown number, and one of the type
`DType` as an unknown member of it. In the body, the claims are known to hold.
:::

:::readable MojoGrimoire.Comptime.forgetting MojoGrimoire.Comptime.declaredConstants
*Rule: constants of a declaration.* The type of every constant is checked,
used or not. One with parameters is checked for all values of them, as a function
is, and two of one name are a `duplicate`: constants are not overloaded. In a
program of several files, a use of a constant reaches what its value calls,
wherever else the constant is used.
:::

```pins
MojoGrimoire.Comptime.addError 14881037303580076214

MojoGrimoire.Comptime.declareChecks 695390271135727560

MojoGrimoire.Comptime.unknownParams 3552919630470989608

MojoGrimoire.Comptime.declaredClaims 6596604236461601668

MojoGrimoire.Comptime.forgetting 118286320386605829

MojoGrimoire.Comptime.declaredConstants 7551908715065764480
```
