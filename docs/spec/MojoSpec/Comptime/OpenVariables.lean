import VersoManual
import MojoGrimoire.Comptime.OpenVariables
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Variables of open types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.ownerOf MojoGrimoire.Comptime.holdsOpen MojoGrimoire.Comptime.completedTy MojoGrimoire.Comptime.openVariable
*Rule: a variable of an open type.* In `var x: P[3, _] = e` the first value tells
what is open: by its type, or by a conversion that determines it, as in
`var x: Optional = 3`. From then on `x` has that one type. A value that does not
tell all is a `typeMismatch`, and a literal of a list for a vector of an unknown
length is `noMatchingInit`. An open type inside the type of a variable,
`List[P[3, _]]`, is a `typeMismatch`, and an open type without a first value is
`invalidType`. The same holds for `ref y: P = x`.
:::

```pins
MojoGrimoire.Comptime.ownerOf 3098836395563312470

MojoGrimoire.Comptime.holdsOpen 1682251579162403660

MojoGrimoire.Comptime.completedTy 7222147648383401880

MojoGrimoire.Comptime.openVariable 1820021958990750079
```
