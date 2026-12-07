import VersoManual
import MojoGrimoire.Check.PlaceCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checks of a place, one case at a time" =>

:::moduleDocs (fingerprint := "6498847367845379979")
:::

What a check of a place does, stated one form of the place at a time, so
that a proof about it depends on these statements rather than on how the
check is written.

:::readable MojoGrimoire.Check.missingGetter_none MojoGrimoire.Check.missingGetter_some MojoGrimoire.Check.rejectMissingGetter_some MojoGrimoire.Check.rejectMissingGetter_none MojoGrimoire.Check.rejectMissingGetter_list (fingerprint := "7846060071681768529")
*Rule: the missing getter of a read subscript.* A subscript of a struct
that declares a setter and no getter gives `missingMethod` of
`__getitem__` when it is read; a subscript of any other type, or of no
known type, gives none. The check that rejects it throws that error when
there is one, and otherwise does nothing. A list has no setter, so the
check does nothing for a subscript of a list.
:::

:::readable MojoGrimoire.Check.checkIndices_def MojoGrimoire.Check.placeTy_var MojoGrimoire.Check.placeTy_field MojoGrimoire.Check.placeTy_index MojoGrimoire.Check.placeTy_transferred MojoGrimoire.Check.subscript_def (fingerprint := "7341576788365108303")
*Rule: typing a place and checking its indices, one case at a time.*
Checking a place's indices types the place when the check fails. Typing a
place that is a variable gives its declared type, a field the field's
type, a subscript the type of the elements of the place it indexes, and a
transferred place the type of the place. Once its index is evaluated, a
subscript requires that no later change invalidates the place and records
a change of an array that may change.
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

:::readable MojoGrimoire.Check.indicesOf_var MojoGrimoire.Check.indicesOf_field MojoGrimoire.Check.indicesOf_index MojoGrimoire.Check.indicesOf_transferred (fingerprint := "10734456774760482692")
*Rule: the indices of a place, one form at a time.* A variable has no
index to check, and a field's indices are those of the place it is in. A
subscript checks the indices of the place it indexes, rejects a receiver
whose type has a setter and no getter, checks its index as an `Int`,
records a change of an array that may change, and rejects a constant
index that is negative or past the last element. A transferred place
needs an origin of its own, checks its indices, and needs a value that may
be transferred out.
:::
