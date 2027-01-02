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

:::readable MojoGrimoire.Comptime.othersOf MojoGrimoire.Comptime.Scope.partly MojoGrimoire.Comptime.Scope.placeOf MojoGrimoire.Comptime.partPlaces MojoGrimoire.Comptime.Scope.variables MojoGrimoire.Comptime.raises MojoGrimoire.Comptime.usesOf MojoGrimoire.Comptime.someValue MojoGrimoire.Comptime.packReads
*Rule: values that another branch needs.* Unless its condition is known in
every instance, a `comptime if` is an `if` for the death of values. A variable
that only another branch reads dies where the chosen one begins, and so does a
value that the chosen branch replaces and another one leaves for what follows.
A value that every branch replaces dies after its last use before the
`comptime if`. When the chosen branch does not go on, what follows the
`comptime if` is read by the others.

This holds for each field on its own in a variable that may be without some of
its fields: the result of an initializer, a variable declared without a value,
and one that a field was moved out of. So each branch of an initializer may set
the same field. An initializer that returns needs all the fields of its result.
In a closure this holds for what it captures by `var` too.
Where another branch reads the owned arguments of `var *a: *Ts`, all of them
count as read.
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

MojoGrimoire.Comptime.othersOf 9389641662851260506

MojoGrimoire.Comptime.Scope.partly 13946864816519379507

MojoGrimoire.Comptime.partPlaces 17313935218762602187

MojoGrimoire.Comptime.Scope.variables 4003548165596963384

MojoGrimoire.Comptime.raises 10219438926750336224

MojoGrimoire.Comptime.usesOf 17771504096995974203

MojoGrimoire.Comptime.someValue 8042425567722177449

MojoGrimoire.Comptime.packReads 14085263885081718108

MojoGrimoire.Comptime.Scope.placeOf 2213349605409562540
```
