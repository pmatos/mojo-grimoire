import VersoManual
import MojoGrimoire.Comptime.OpenVariables
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Variables of open types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.holdsOpen MojoGrimoire.Comptime.completedTy MojoGrimoire.Comptime.fitsLoosely MojoGrimoire.Comptime.openVariable
*Rule: a variable of an open type.* In `var x: P[3, _] = e` the first value tells
what is open: by its type, or by a conversion that determines it, as in
`var x: Optional = 3`. From then on `x` has that one type. A value that does not
tell all is a `typeMismatch`, and a literal in brackets or braces that does not is
`noMatchingInit`, `[]` and `{}` among them. The elements of a comprehension come too late to
tell anything: it is a `typeMismatch`, or `missingMethod` for a type that cannot be
filled so. An open type inside the type of a variable,
`List[P[3, _]]`, is a `typeMismatch`, and an open type without a first value is
`invalidType`. The same holds for `ref y: P = x`.

A default value that names a parameter which the type leaves open is not compared
with what the value has: for `struct Z[a: Int, b: Int = a + 1]`,
`var x: Z[_] = Z[3, 9](1)` gives `x` the type `Z[3, 9]`. As the type of an
argument, `Z[_]` does not take a `Z[3, 9]`.
:::

```pins
MojoGrimoire.Comptime.fitsLoosely 167224236063126536

MojoGrimoire.Comptime.holdsOpen 1682251579162403660

MojoGrimoire.Comptime.completedTy 1437668826546304261

MojoGrimoire.Comptime.openVariable 11722382631521223671
```
