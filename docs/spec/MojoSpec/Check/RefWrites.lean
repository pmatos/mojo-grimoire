import VersoManual
import MojoGrimoire.Check.RefWrites
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writes through a reference variable" =>

:::moduleDocs (fingerprint := "11842651570517921208")
:::

A variable `r` bound with `ref` to a variable `y` may be `y` only. A valid assignment `r = e` needs a reference that may be changed through, records the change on `y`, as a whole, and then reads `r`. So, where ownership is validated, `r` is still valid after the value and `y` is initialized. `y` is found initialized in the state that the value leaves. The value is evaluated after `y` is read, so `y` holds a value before the assignment wherever validating the value leaves the variables as they were; the soundness of references shows it under further conditions. When every reference in scope points into whole variables, as a reference to an `Int` or a `Bool` variable does, the change invalidates no reference.

:::readable MojoGrimoire.Check.RefFacts.VarOrigins (fingerprint := "2478389655184488825")
*Definition: references into whole variables.* The references among the variables in scope point into whole variables when each origin of each of them is a variable.
:::

:::readable MojoGrimoire.Check.RefFacts.resolvePlace_refVar (fingerprint := "10644852680196975378")
A variable bound with `ref` to the variable `y` may be `y` only.
:::

:::readable MojoGrimoire.Check.RefFacts.forIn_keep MojoGrimoire.Check.RefFacts.invalidatedBy_varOrigins (fingerprint := "243965085266234146")
A loop whose every step keeps the value it is given gives that value. A change invalidates no reference into a whole variable.
:::

:::readable MojoGrimoire.Check.RefFacts.changePlace_refVar (fingerprint := "16590214251943313185")
A change of a variable bound with `ref` to the variable `y` is recorded on `y`, as a whole. When every reference in scope points into whole variables, it invalidates none, and it changes nothing else.
:::

:::readable MojoGrimoire.Check.RefFacts.requireMutable_alias (fingerprint := "12894035913881390018")
A variable bound with `ref` may be changed exactly when the reference may be changed through; requiring it changes nothing.
:::

:::readable MojoGrimoire.Check.RefFacts.readAlias_refVar (fingerprint := "12722443548095285390")
Where ownership is validated, a valid read of a variable `r` bound with `ref` to the variable `y` finds `r` not invalidated and `y` initialized.
:::

:::readable MojoGrimoire.Check.RefFacts.assignRef_end (fingerprint := "431636106423646078")
The end of a valid assignment through a variable `r` bound with `ref` to the variable `y`, once the value is validated: the change is recorded on `y`, and `r` is then read under the invalidations that held before the value. Where ownership is validated, `r` is found still valid, not invalidated before the value, and `y` initialized.
:::

:::readable MojoGrimoire.Check.RefFacts.assignValue (fingerprint := "15608136591830931933")
*Definition: the value of an assignment to a variable.* Once the target `x` is validated, the value `e` is validated against the type of `x`: as an initial value when it is a list literal whose element type is not yet known, or a literal of `Int`s of the wrong length, and otherwise with the types of its operands first and its implicit copies last.
:::

:::readable MojoGrimoire.Check.RefFacts.checkAssign_refVar (fingerprint := "14565687986253924463")
A valid assignment `r = e`, where `r` is bound with `ref` to the variable `y`, needs a reference that may be changed through. It validates the value, then the construction that the value may make. If `r` is still bound so after the value, and every reference in scope points into whole variables, the assignment records the change on `y` and changes nothing else. Where ownership is validated, `r` is then still valid, it was not invalidated before the value, and `y` is initialized.
:::
