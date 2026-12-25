import VersoManual
import MojoGrimoire.Comptime.Parameters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters of a declaration for all values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.unknownParams MojoGrimoire.Comptime.declaredClaims
*Rule: parameters and claims of a declaration.* A parameter in brackets needs a
type or a bound, and a name that no other parameter has (`duplicate`). One
without a default value may not follow one that has one, unless it is given by
name only. Either error is `invalidParameter`. A default value and a claim must be valid for all values of the
parameters. Neither may use an argument of the call (`valueAsType`). A
parameter of the type `SIMDLength` stands as an unknown number, and one of the
type `DType` as an unknown member of it. A parameter `*Ts` stands as one unknown type for
each text that is an index of it. In the body, the claims are known to hold, and
so they are in the signature itself.
:::

:::readable MojoGrimoire.Comptime.conditionClaim
*Rule: claims in branches.* In the branch that `comptime if c` chooses, `c`
is known to hold, and in the other its opposite. After `comptime assert c`, `c`
is known.
:::

:::readable MojoGrimoire.Comptime.errorStmt MojoGrimoire.Comptime.addError MojoGrimoire.Comptime.declareChecks
*Definition: the place of an error.* An error of a parameter or of a claim
stands where the declaration does, and one of a constant where it is first used.
:::

:::readable MojoGrimoire.Comptime.onlyOnce
*Rule: one name, one closure.* Two functions with one name inside one function are
`duplicate` when their parameters have the same types, and two closures always
are. It does not matter that they stand in separate blocks. A type that names a
parameter in brackets of the function counts as it is written.
:::

```pins
MojoGrimoire.Comptime.onlyOnce 8166044225239448937

MojoGrimoire.Comptime.unknownParams 12795836077654827197

MojoGrimoire.Comptime.declaredClaims 17584147800690534950

MojoGrimoire.Comptime.conditionClaim 1870864407755693301

MojoGrimoire.Comptime.errorStmt 1357262150539369039

MojoGrimoire.Comptime.addError 14881037303580076214

MojoGrimoire.Comptime.declareChecks 14145706834961638414
```
