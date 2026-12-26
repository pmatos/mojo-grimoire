import VersoManual
import MojoGrimoire.Comptime.Unread
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Compile-time values that nothing reads: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.unreadPrefix MojoGrimoire.Comptime.argumentValue MojoGrimoire.Comptime.isUnread MojoGrimoire.Comptime.readAll MojoGrimoire.Comptime.readValue
*Rule: an argument that cannot be computed.* A value whose computation fails is
`failedEvaluation` where something reads it. As the argument of a parameter in
brackets it is no error by itself. With
```
struct P[n: Int]:
    var a: Int
```
`P[bad()](3)` is a value like any other, and only code that is reached and names
its `n` is rejected. An array reads its length, and a list, an array or an `Optional` the parameters of
the type of its elements.
:::

:::readable MojoGrimoire.Comptime.valuesIn MojoGrimoire.Comptime.lateValues
*Definition: the values computed after the end of a path.* They are the constants that a statement
names, each `comptime (e)` in it, and the arguments that it gives parameters in brackets.
`_ = comptime (e)` computes nothing.
:::

```pins
MojoGrimoire.Comptime.unreadPrefix 1455622634138680441

MojoGrimoire.Comptime.argumentValue 10766240931447149715

MojoGrimoire.Comptime.isUnread 6335949607133361994

MojoGrimoire.Comptime.readAll 12153496200387099862

MojoGrimoire.Comptime.readValue 4209939810354308809

MojoGrimoire.Comptime.valuesIn 6031914465383937696

MojoGrimoire.Comptime.lateValues 1310779111407384757
```
