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

MojoGrimoire.Comptime.Part 0

MojoGrimoire.Comptime.Place.isPart 0

MojoGrimoire.Comptime.Place.partsRead 0

MojoGrimoire.Comptime.Expr.partsRead 0

MojoGrimoire.Comptime.Expr.listPartsRead 0

MojoGrimoire.Comptime.unset 0

MojoGrimoire.Comptime.Stmt.partsFirst 0

MojoGrimoire.Comptime.Stmt.blockPartsFirst 0

MojoGrimoire.Comptime.Place.opens 0

MojoGrimoire.Comptime.Expr.opens 0

MojoGrimoire.Comptime.Expr.listOpens 0

MojoGrimoire.Comptime.Stmt.opens 0

MojoGrimoire.Comptime.Stmt.blockOpens 0
```
