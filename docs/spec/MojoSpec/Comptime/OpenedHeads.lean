import VersoManual
import MojoGrimoire.Comptime.OpenedHeads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Open types in functions inside functions: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.ownerOf MojoGrimoire.Comptime.Meaning.written? MojoGrimoire.Comptime.sourceWithLocals MojoGrimoire.Comptime.openedHead
*Rule: open types inside a function.* A constant of a block may name an open type, as
one of the file may: after `comptime Q = P[3, _]`, `var x: Q = e` takes the rest from
`e`. A function inside another, a closure or a `lambda` too, may take arguments of open types. What
these leave open are parameters of its own, which only the arguments of a call give.
:::

```pins
MojoGrimoire.Comptime.ownerOf 3098836395563312470

MojoGrimoire.Comptime.Meaning.written? 4546431754456500310

MojoGrimoire.Comptime.sourceWithLocals 11427234065446928424

MojoGrimoire.Comptime.openedHead 227639239001921649
```
