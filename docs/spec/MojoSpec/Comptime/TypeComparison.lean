import VersoManual
import MojoGrimoire.Comptime.TypeComparison
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types as values that are compared: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.typesCompared?
*Rule: comparing types.* `T == U` and `T != U` compare two types (`sameType`).
For a type parameter $`T` and something else, `T == 1` is a `missingMethod`,
since the traits of $`T` give a value of $`T` its methods, not $`T` itself. With
$`T` on the right, `1 == T` is a `noMatchingMethod` for a literal and a
`typeMismatch` for another value.
:::

:::readable MojoGrimoire.Comptime.noTypesInTuple
*Rule: no tuple of types.* `(T, U)` with a type among its parts is a
`noMatchingInit`, so `comptime match (T, U)` is no way to match two types.
:::

:::readable MojoGrimoire.Comptime.typePatternError? MojoGrimoire.Comptime.firstTypeError?
*Rule: patterns for a type.* When the subject of a `comptime match` is a type, a
pattern that is no comparison is an error: a tuple, struct or list pattern is an
`invalidPattern`, `.c` a `missingMethod`, `.c(p)` a `caseWithoutType`, and
`E.c` a `valueAsType`.
:::

```pins

MojoGrimoire.Comptime.typesCompared? 3654840637188140304

MojoGrimoire.Comptime.noTypesInTuple 4490968719194244995

MojoGrimoire.Comptime.typePatternError? 12205417557760710076

MojoGrimoire.Comptime.firstTypeError? 10765307446965151654
```
