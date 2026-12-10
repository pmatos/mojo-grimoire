import VersoManual
import MojoGrimoire.Soundness.StructArgCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a field read" =>

:::moduleDocs
:::

Validating a field read of a struct parameter finds the parameter, types the place by the struct declarations and reads it, changing nothing; the place goes through no element of an `Int` and has no index. A `read` parameter cannot change, so validation rejects its field passed to a `mut` parameter.

:::readable MojoGrimoire.Soundness.placeRoot_of_fieldSteps MojoGrimoire.Soundness.shapeOf_fields MojoGrimoire.Soundness.rejectIntElem_fields
A place of fields starts from its variable, its shape is its variable followed by its fields, with no element of an `Int`, so passing it rejects nothing on that count.
:::

:::readable MojoGrimoire.Soundness.lookupFound MojoGrimoire.Soundness.placeTyFound
Looking up a variable finds the innermost one of its name, and typing a place of fields succeeds only when its variable is in scope.
:::

:::readable MojoGrimoire.Soundness.fieldTyped MojoGrimoire.Soundness.fieldUse
Reading or copying a field read of a struct parameter, and validating it as an operand, changes nothing and types it at the type its path of fields leads to.
:::

:::readable MojoGrimoire.Soundness.fieldNotMutable
A field of a `read` struct parameter cannot change: requiring that it may rejects.
:::

```pins
MojoGrimoire.Soundness.placeRoot_of_fieldSteps 4976097770918477059

MojoGrimoire.Soundness.shapeOf_fields 4632232726711958913

MojoGrimoire.Soundness.rejectIntElem_fields 15145425195622508318

MojoGrimoire.Soundness.lookupFound 11941765797722862527

MojoGrimoire.Soundness.placeTyFound 4606921223617851546

MojoGrimoire.Soundness.fieldTyped 10191299338625759475

MojoGrimoire.Soundness.fieldUse 964308703275293772

MojoGrimoire.Soundness.fieldNotMutable 13274094428138871532
```
