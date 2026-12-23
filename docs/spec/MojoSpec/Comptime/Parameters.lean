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
parameters. Neither may use an argument of the call (`valueAsType`). In the body, the claims are known to hold.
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

```pins

MojoGrimoire.Comptime.unknownParams 5891001257928626262

MojoGrimoire.Comptime.declaredClaims 3901373190655325335

MojoGrimoire.Comptime.widen 8705453441604879001

MojoGrimoire.Comptime.withFacts 16323363837926962858

MojoGrimoire.Comptime.conditionClaim 428247077656817201

MojoGrimoire.Comptime.errorStmt 1357262150539369039

MojoGrimoire.Comptime.addError 14881037303580076214

MojoGrimoire.Comptime.declareChecks 695390271135727560
```
