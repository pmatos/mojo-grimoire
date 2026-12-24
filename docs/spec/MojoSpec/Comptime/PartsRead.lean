import VersoManual
import MojoGrimoire.Comptime.PartsRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Fields that a branch reads and sets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Part MojoGrimoire.Comptime.Place.isPart MojoGrimoire.Comptime.Place.partsRead MojoGrimoire.Comptime.Expr.partsRead MojoGrimoire.Comptime.Expr.listPartsRead
*Definition: parts.* A part of a value is a variable with a path of fields, and
the whole variable has the empty path. An expression reads the part that each of
its places names. A place behind an element or a call reads the part before it.
:::

:::readable MojoGrimoire.Comptime.unset MojoGrimoire.Comptime.Stmt.partsFirst MojoGrimoire.Comptime.Stmt.blockPartsFirst
*Definition: parts read before they are set.* A block reads a part when some
path through it uses the value that the part has before the block. An
assignment to a part sets it, with all that lies in it. A block sets a part when
each path to its end does. A loop sets none, since it may run no round.
:::

:::readable MojoGrimoire.Comptime.Place.opens MojoGrimoire.Comptime.Expr.opens MojoGrimoire.Comptime.Expr.listOpens MojoGrimoire.Comptime.Stmt.opens MojoGrimoire.Comptime.Stmt.blockOpens
*Definition: variables without some parts.* A variable may lack a value in some
of its parts after a declaration without a value and after a transfer
$`\mathtt{x.f\^}`.
:::

```pins

MojoGrimoire.Comptime.Part 3100857823797563611

MojoGrimoire.Comptime.Place.isPart 13592391084119911816

MojoGrimoire.Comptime.Place.partsRead 5696715213989868544

MojoGrimoire.Comptime.Expr.partsRead 8928277240308326791

MojoGrimoire.Comptime.Expr.listPartsRead 2102202946167465072

MojoGrimoire.Comptime.unset 9761682104109801729

MojoGrimoire.Comptime.Stmt.partsFirst 7081513056104505943

MojoGrimoire.Comptime.Stmt.blockPartsFirst 13338668891392466674

MojoGrimoire.Comptime.Place.opens 12278855298529942941

MojoGrimoire.Comptime.Expr.opens 13283999485455231790

MojoGrimoire.Comptime.Expr.listOpens 11994219578795868245

MojoGrimoire.Comptime.Stmt.opens 12076759472067572341

MojoGrimoire.Comptime.Stmt.blockOpens 18080161174638156286
```
