import VersoManual
import MojoGrimoire.Parse.PlainType
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that nothing goes on from: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.plainType
*Rule: where a type ends.* In a pattern, `Box[Int](x)` is a case of the type
`Box[Int]`, and the bound `def() & Copyable` of a parameter joins two traits. There
a type ends before the parenthesis or the `&`.
:::

```pins

MojoGrimoire.Parse.plainType 10267340752502491640
```
