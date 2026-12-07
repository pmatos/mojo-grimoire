import VersoManual
import MojoGrimoire.Soundness.StructArgCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a field read" =>

:::moduleDocs (fingerprint := "12893664150253529184")
:::

Validating a field read of a struct parameter finds the parameter, types the place by the struct declarations and reads it, changing nothing; the place goes through no element of an `Int` and has no index. A `read` parameter cannot change, so validation rejects its field passed to a `mut` parameter.

:::readable MojoGrimoire.Soundness.placeRoot_of_fieldSteps MojoGrimoire.Soundness.shapeOf_fields MojoGrimoire.Soundness.rejectIntElem_fields (fingerprint := "548084030796474364")
A place of fields starts from its variable, its shape is its variable followed by its fields, with no element of an `Int`, so passing it rejects nothing on that count.
:::

:::readable MojoGrimoire.Soundness.lookupFound MojoGrimoire.Soundness.placeTyFound (fingerprint := "11265137014605207506")
Looking up a variable finds the innermost one of its name, and typing a place of fields succeeds only when its variable is in scope.
:::

:::readable MojoGrimoire.Soundness.fieldTyped MojoGrimoire.Soundness.fieldUse (fingerprint := "6561232308809447721")
Reading or copying a field read of a struct parameter, and validating it as an operand, changes nothing and types it at the type its path of fields leads to.
:::

:::readable MojoGrimoire.Soundness.fieldNotMutable (fingerprint := "2120844483600416200")
A field of a `read` struct parameter cannot change: requiring that it may rejects.
:::
