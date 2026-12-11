import VersoManual
import MojoGrimoire.Check.CallCleanupCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expression destructions and deferred getters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.placeDrops_var MojoGrimoire.Check.placeDrops_field MojoGrimoire.Check.placeDrops_index MojoGrimoire.Check.exprDrops_int MojoGrimoire.Check.exprDrops_bool MojoGrimoire.Check.exprDrops_place MojoGrimoire.Check.exprDrops_call MojoGrimoire.Check.exprDrops_unary MojoGrimoire.Check.exprDrops_binary MojoGrimoire.Check.exprsDrops_nil MojoGrimoire.Check.exprsDrops_cons MojoGrimoire.Check.getterHasCleanup_call MojoGrimoire.Check.getterHasCleanup_int MojoGrimoire.Check.getterHasCleanup_bool MojoGrimoire.Check.getterHasCleanup_place MojoGrimoire.Check.getterHasCleanup_unary MojoGrimoire.Check.getterHasCleanup_binary MojoGrimoire.Check.gettersHaveCleanup_nil MojoGrimoire.Check.gettersHaveCleanup_cons
A variable, a field of a place, a literal and the forms built from them hold the destructions of their parts. A call has cleanup until its getter is called only when it reads a getter late, and a literal, a place and an operator have none.
:::

```pins
MojoGrimoire.Check.placeDrops_var 13926137944496030823

MojoGrimoire.Check.placeDrops_field 3634059848531003586

MojoGrimoire.Check.placeDrops_index 169154988182970548

MojoGrimoire.Check.exprDrops_int 6663878812533335638

MojoGrimoire.Check.exprDrops_bool 7674228895441179636

MojoGrimoire.Check.exprDrops_place 13196089684253244244

MojoGrimoire.Check.exprDrops_call 2022819187440850572

MojoGrimoire.Check.exprDrops_unary 6963587975490430365

MojoGrimoire.Check.exprDrops_binary 12259451043295465526

MojoGrimoire.Check.exprsDrops_nil 13867889321855900269

MojoGrimoire.Check.exprsDrops_cons 8970500751230289434

MojoGrimoire.Check.getterHasCleanup_call 1767973907658587156

MojoGrimoire.Check.getterHasCleanup_int 8302791817849958298

MojoGrimoire.Check.getterHasCleanup_bool 13695360499618572464

MojoGrimoire.Check.getterHasCleanup_place 10410832934245147730

MojoGrimoire.Check.getterHasCleanup_unary 15490681279281313874

MojoGrimoire.Check.getterHasCleanup_binary 6161103673807886294

MojoGrimoire.Check.gettersHaveCleanup_nil 8586772862250352903

MojoGrimoire.Check.gettersHaveCleanup_cons 10181874745792994473
```
