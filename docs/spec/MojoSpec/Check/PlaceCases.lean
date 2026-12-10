import VersoManual
import MojoGrimoire.Check.PlaceCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with a place, case by case" =>

:::moduleDocs (fingerprint := "3138778251488942541")
:::

Validation finds the variable of a place, types and shapes the place by
its form, reads or copies it, requires it initialized, unchanged since a
point or mutable, and locates it as an argument. Each fact below states
one case; the missing getter, the typing and the indices of a place, and
the subscript of an array, have their cases here too.

:::readable MojoGrimoire.Check.findVar_run MojoGrimoire.Check.lookup_run (fingerprint := "16179009928010745741")
Finding a variable gives the innermost one of its name and changes nothing; looking one up fails when there is none.
:::

:::readable MojoGrimoire.Check.placeTy_var MojoGrimoire.Check.placeTy_field MojoGrimoire.Check.placeTy_index MojoGrimoire.Check.placeTy_transferred MojoGrimoire.Check.shapeOf_var MojoGrimoire.Check.shapeOf_field MojoGrimoire.Check.shapeOf_index MojoGrimoire.Check.shapeOf_transferred (fingerprint := "7560843482462473809")
A variable has its own type and shape; a field the type its struct declares and the shape of its base with the field; an element the type of an element and the shape of its base with an element step; `q^` the type and shape of `q`.
:::

:::readable MojoGrimoire.Check.splitPlace_var MojoGrimoire.Check.splitPlace_field MojoGrimoire.Check.indexed_var MojoGrimoire.Check.indexed_field MojoGrimoire.Check.indicesOf_atVar MojoGrimoire.Check.indicesOf_atField MojoGrimoire.Check.checkIndices_eq MojoGrimoire.Check.throughGetter_index_var MojoGrimoire.Check.checkIndices_var (fingerprint := "16218197222332665444")
A variable is its own root with an empty path, and a field extends the path of its base unless the base goes through an element. A variable and a field add no index to check; checking a place's indices types each place it indexes as it goes, unless the place goes through a struct's getter. An element of a variable whose type declares neither a getter nor a setter goes through none, and a variable has no index to check.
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

:::readable MojoGrimoire.Check.missingGetter_none MojoGrimoire.Check.missingGetter_some MojoGrimoire.Check.rejectMissingGetter_some MojoGrimoire.Check.rejectMissingGetter_none MojoGrimoire.Check.rejectMissingGetter_list (fingerprint := "7846060071681768529")
*Rule: the missing getter of a read subscript.* A subscript of a struct
that declares a setter and no getter gives `missingMethod` of
`__getitem__` when it is read; a subscript of any other type, or of no
known type, gives none. The check that rejects it throws that error when
there is one, and otherwise does nothing. A list has no setter, so the
check does nothing for a subscript of a list.
:::

:::readable MojoGrimoire.Check.typePlace_var MojoGrimoire.Check.typePlace_field MojoGrimoire.Check.typePlace_index MojoGrimoire.Check.typePlace_transferred (fingerprint := "5208402040585479206")
*Rule: typing a place, one form at a time.* A place that is a variable is
looked up. A field types the place it is in, then its own type. A
subscript types the place it indexes, rejects a receiver whose type has a
setter and no getter, checks its index, and gives the type of the element
read. A transferred place types the place, and rejects a transfer of a
place with no origin of its own, or of one that may not change, unless
values of its type are used by value.
:::

:::readable MojoGrimoire.Check.indicesOf_index MojoGrimoire.Check.indicesOf_transferred (fingerprint := "3178742218983505799")
*Rule: the indices of a place, one form at a time.* A variable and a field
are covered above. A
subscript checks the indices of the place it indexes, types that place
when it is asked to, and must then find a type that can be indexed and is
not a struct with a setter and no getter, then rejects a receiver
whose type has a setter and no getter, checks its index as an `Int`,
records a change of an array that may change, and rejects a constant
index that is negative or past the last element. A transferred place
needs an origin of its own, checks its indices, and needs a value that may
be transferred out.
:::

:::readable MojoGrimoire.Check.subscript_def (fingerprint := "6139517631381420309")
*Rule: the subscript of an array.* Once its index is evaluated, a
subscript requires that no later change invalidates the place, and records
a change of an array that may change.
:::
