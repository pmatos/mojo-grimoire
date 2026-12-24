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
type `DType` as an unknown member of it. In the body, the claims are known to
hold.
:::

:::readable MojoGrimoire.Comptime.widen MojoGrimoire.Comptime.withFacts MojoGrimoire.Comptime.conditionClaim
*Rule: claims in branches.* In the branch that `comptime if c` chooses, `c`
is known to hold, and in the other its opposite. After `comptime assert c`, `c`
is known. Where `conforms_to(T, K)` is known, `T` has what `K` promises.
:::

:::readable MojoGrimoire.Comptime.errorStmt MojoGrimoire.Comptime.addError MojoGrimoire.Comptime.declareChecks
*Definition: the place of an error.* The errors of a constant, of a parameter and
of a claim stand where the declaration does.
:::

:::readable MojoGrimoire.Comptime.onlyOnce
*Rule: one name, one closure.* Two functions with one name inside one function are
`duplicate` when their parameters have the same types, and two closures always
are. It does not matter that they stand in separate blocks. A type that names a
parameter in brackets of the function counts as it is written.
:::

```pins

MojoGrimoire.Comptime.onlyOnce 8166044225239448937

MojoGrimoire.Comptime.unknownParams 17772428090910227715

MojoGrimoire.Comptime.declaredClaims 6596604236461601668

MojoGrimoire.Comptime.widen 8705453441604879001

MojoGrimoire.Comptime.withFacts 16323363837926962858

MojoGrimoire.Comptime.conditionClaim 1870864407755693301

MojoGrimoire.Comptime.errorStmt 1357262150539369039

MojoGrimoire.Comptime.addError 14881037303580076214

MojoGrimoire.Comptime.declareChecks 695390271135727560
```
