import VersoManual
import MojoGrimoire.Check.RefWrites
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writes through a reference variable" =>

:::moduleDocs
:::

A variable `r` bound with `ref` to a variable `y` may be `y` only. A valid assignment `r = e` needs a reference that may be changed through, records the change on `y`, as a whole, and then reads `r`. So, where ownership is validated, `r` is still valid after the value and `y` is initialized. `y` is found initialized in the state that the value leaves. The value is evaluated after `y` is read, so `y` holds a value before the assignment wherever validating the value leaves the variables as they were; the soundness of references shows it under further conditions. When every reference in scope points into whole variables, as a reference to an `Int` or a `Bool` variable does, the change invalidates no reference.

:::readable MojoGrimoire.Check.RefFacts.VarOrigins
*Definition: references into whole variables.* The references among the variables in scope point into whole variables when each origin of each of them is a variable.
:::

:::readable MojoGrimoire.Check.RefFacts.resolvePlace_refVar
A variable bound with `ref` to the variable `y` may be `y` only.
:::

:::readable MojoGrimoire.Check.RefFacts.forIn_keep MojoGrimoire.Check.RefFacts.invalidatedBy_varOrigins
A loop whose every step keeps the value it is given gives that value. A change invalidates no reference into a whole variable.
:::

:::readable MojoGrimoire.Check.RefFacts.changePlace_refVar
A change of a variable bound with `ref` to the variable `y` is recorded on `y`, as a whole. When every reference in scope points into whole variables, it invalidates none, and it changes nothing else.
:::

:::readable MojoGrimoire.Check.RefFacts.requireMutable_alias
A variable bound with `ref` may be changed exactly when the reference may be changed through; requiring it changes nothing.
:::

:::readable MojoGrimoire.Check.RefFacts.readAlias_refVar
Where ownership is validated, a valid read of a variable `r` bound with `ref` to the variable `y` finds `r` not invalidated and `y` initialized.
:::

:::readable MojoGrimoire.Check.RefFacts.assignRef_end
The end of a valid assignment through a variable `r` bound with `ref` to the variable `y`, once the value is validated: the change is recorded on `y`, and `r` is then read under the invalidations that held before the value. Where ownership is validated, `r` is found still valid, not invalidated before the value, and `y` initialized.
:::

:::readable MojoGrimoire.Check.RefFacts.assignValue
*Definition: the value of an assignment to a variable.* Once the target `x` is validated, the value `e` is validated against the type of `x`: as an initial value when it is a list literal whose element type is not yet known, or a literal of `Int`s of the wrong length, and otherwise with the types of its operands first and its implicit copies last.
:::

:::readable MojoGrimoire.Check.RefFacts.checkAssign_refVar
A valid assignment `r = e`, where `r` is bound with `ref` to the variable `y`, needs a reference that may be changed through. It validates the value, then the construction that the value may make. If `r` is still bound so after the value, and every reference in scope points into whole variables, the assignment records the change on `y` and changes nothing else. Where ownership is validated, `r` is then still valid, it was not invalidated before the value, and `y` is initialized.
:::

```pins
MojoGrimoire.Check.RefFacts.VarOrigins 2478389655184488825

MojoGrimoire.Check.RefFacts.resolvePlace_refVar 10644852680196975378

MojoGrimoire.Check.RefFacts.forIn_keep 4870783237064728329

MojoGrimoire.Check.RefFacts.invalidatedBy_varOrigins 16034027520672184484

MojoGrimoire.Check.RefFacts.changePlace_refVar 12198916361858825135

MojoGrimoire.Check.RefFacts.requireMutable_alias 12894035913881390018

MojoGrimoire.Check.RefFacts.readAlias_refVar 12722443548095285390

MojoGrimoire.Check.RefFacts.assignRef_end 14663172436968290467

MojoGrimoire.Check.RefFacts.assignValue 11391393037511725481

MojoGrimoire.Check.RefFacts.checkAssign_refVar 2091175646293199325
```
