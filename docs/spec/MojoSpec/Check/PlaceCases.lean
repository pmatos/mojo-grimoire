import VersoManual
import MojoGrimoire.Check.PlaceCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with a place, case by case" =>

:::moduleDocs (fingerprint := "5027942917504098009")
:::

Validation finds the variable of a place, types and shapes the place by its form, reads or copies it, requires it initialized, unchanged since a point or mutable, and locates it as an argument. Each fact below states one case.

:::readable MojoGrimoire.Check.findVar_run MojoGrimoire.Check.lookup_run (fingerprint := "16179009928010745741")
Finding a variable gives the innermost one of its name and changes nothing; looking one up fails when there is none.
:::

:::readable MojoGrimoire.Check.placeTy_var MojoGrimoire.Check.placeTy_field MojoGrimoire.Check.placeTy_index MojoGrimoire.Check.placeTy_transferred MojoGrimoire.Check.shapeOf_var MojoGrimoire.Check.shapeOf_field MojoGrimoire.Check.shapeOf_index MojoGrimoire.Check.shapeOf_transferred (fingerprint := "7560843482462473809")
A variable has its own type and shape; a field the type its struct declares and the shape of its base with the field; an element the type of an element and the shape of its base with an element step; `q^` the type and shape of `q`.
:::

:::readable MojoGrimoire.Check.splitPlace_var MojoGrimoire.Check.splitPlace_field MojoGrimoire.Check.indexed_var MojoGrimoire.Check.indexed_field MojoGrimoire.Check.indicesOf_atVar MojoGrimoire.Check.indicesOf_atField MojoGrimoire.Check.checkIndices_eq (fingerprint := "11249613292486013341")
A variable is its own root with an empty path, and a field extends the path of its base unless the base goes through an element. A variable and a field add no index to check; checking a place's indices types the place first.
:::

:::readable MojoGrimoire.Check.requireInit_eq MojoGrimoire.Check.flowThrow_run (fingerprint := "11238604286528271098")
Requiring a place initialized rejects, where ownership is validated, a place with a part uninitialized, moved out or built from its fields; such a rejection changes nothing elsewhere.
:::

:::readable MojoGrimoire.Check.readPlace_eq MojoGrimoire.Check.copyPlace_eq MojoGrimoire.Check.usePlace_true MojoGrimoire.Check.usePlace_false (fingerprint := "10119877379206616426")
Reading a place types it, then requires it initialized, or, through a reference, the reference valid and every place it may point into initialized. Copying reads it and requires an implicit copy. A place is used by reference or copied.
:::

:::readable MojoGrimoire.Check.intIndexed_of_shape MojoGrimoire.Check.rejectIntElem_of_not (fingerprint := "13103111101315842644")
A place whose shape is the same in every state, as that of a variable and its fields is, and has no element of an `Int`, is not read through one, and passing it rejects nothing on that count.
:::

:::readable MojoGrimoire.Check.requireMutable_eq MojoGrimoire.Check.canChange_readOnly (fingerprint := "6899573824946526847")
Requiring a place mutable rejects unless its variable's access may change and the place is not reached through a transfer. A `read` access may not change.
:::

:::readable MojoGrimoire.Check.requireUnchanged_eq MojoGrimoire.Check.passedPlace_eq MojoGrimoire.Check.placeShape_eq (fingerprint := "16589507193879526829")
Requiring a place unchanged looks, if anything changed since, at the shape of each place it may be. A place passed to a call is passed as the places it may be, with their shapes, which are those found where a shape is found.
:::

:::readable MojoGrimoire.Check.subscriptsMutable_eq MojoGrimoire.Check.mayChange_eq (fingerprint := "14468380941510937082")
A place reached through a transfer is not passed on mutably; any other is when its variable is found and its access lets a subscript change it.
:::
