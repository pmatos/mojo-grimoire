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
A place of fields starts from its variable, its shape is its variable followed by exactly those fields in order, with no element of an `Int`, so passing it rejects nothing on that count.
:::

:::readable MojoGrimoire.Soundness.lookupFound MojoGrimoire.Soundness.placeTyFound
Looking up a variable finds the innermost one of its name, and typing a place of fields succeeds only when its variable is in scope.
:::

:::readable MojoGrimoire.Soundness.StructParamRoot MojoGrimoire.Soundness.ReadOnlyRoot MojoGrimoire.Soundness.LocalVars.readOnlyRoot
A place can name a whole parameter such as `p` or a path such as `p.inner.n`. In either case its root is `p`. When the parameter list and the current scope both contain this root, the binding must have the declared struct type and a suitable convention. Some uses require it to be read-only. An ordinary local scope supplies this guarantee for every struct parameter. During construction it suffices to establish it for the particular argument.
:::

:::readable MojoGrimoire.Soundness.ReadableRoot MojoGrimoire.Soundness.ReadOnlyRoot.readable
For a read, either a `read` or a `mut` parameter of the declared struct type suffices at the root. A read-only root always meets this condition.
:::

:::readable MojoGrimoire.Soundness.fieldTyped MojoGrimoire.Soundness.fieldUse
Reading or copying a scalar field of a borrowed struct parameter preserves the state. The operand has the type at the end of its field path, even while another binding holds a receiver under construction.
:::

:::readable MojoGrimoire.Soundness.fieldNotMutable
Validation rejects a mutable borrow of a field whose root is a read-only struct parameter.
:::

```pins
MojoGrimoire.Soundness.placeRoot_of_fieldSteps 4976097770918477059

MojoGrimoire.Soundness.shapeOf_fields 10726594537398314782

MojoGrimoire.Soundness.rejectIntElem_fields 15145425195622508318

MojoGrimoire.Soundness.lookupFound 11941765797722862527

MojoGrimoire.Soundness.placeTyFound 4606921223617851546

MojoGrimoire.Soundness.ReadOnlyRoot 2269844025975606658

MojoGrimoire.Soundness.LocalVars.readOnlyRoot 1462037117625917481

MojoGrimoire.Soundness.fieldTyped 15613439971964131114

MojoGrimoire.Soundness.fieldUse 4608005422333080964

MojoGrimoire.Soundness.fieldNotMutable 93898136994894153

MojoGrimoire.Soundness.ReadableRoot 7976194867628423812

MojoGrimoire.Soundness.ReadOnlyRoot.readable 7655359846402273972

MojoGrimoire.Soundness.StructParamRoot 12203956643159433351
```
