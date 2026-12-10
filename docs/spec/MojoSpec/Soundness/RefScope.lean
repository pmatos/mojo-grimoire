import VersoManual
import MojoGrimoire.Soundness.RefScope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "References when a scope ends" =>

:::moduleDocs
:::

Leaving a scope drops the variables declared in it, which are the newest. A reference that stays must not lose its origins. It never does, because the origins of a reference start from variables declared before it. So the agreement between the references of validation and those of execution still holds in the outer scope.

:::readable MojoGrimoire.Soundness.PositionalRooted
*Definition: origins declared before their references.* The variables of validation are listed from the newest to the oldest. They satisfy the positional condition when each origin of each reference starts from a variable declared before that reference, and that variable is no reference. The list of no variables satisfies it. A list with a new variable satisfies it when the older variables do and each origin of the new variable, if it is a reference, starts from one of them that is no reference.
:::

:::readable MojoGrimoire.Soundness.PositionalRooted.start MojoGrimoire.Soundness.PositionalRooted.aligned
Where no variable is a reference, as at the start of a function, the positional condition holds. It depends only on the names, the types and the access of the variables, and not on which of their parts are initialized.
:::

:::readable MojoGrimoire.Soundness.PositionalRooted.drop MojoGrimoire.Soundness.PositionalRooted.rooted
Dropping the newest variables keeps the positional condition. When the names of the variables are distinct, the condition gives that each origin starts from a variable in scope that is no reference.
:::

:::readable MojoGrimoire.Soundness.find_kept_scope
When the names of the variables are distinct, a name that is found after the newest variables are dropped finds the same variable as before.
:::

:::readable MojoGrimoire.Soundness.RefFrame.exit_positional
*Theorem: leaving a scope keeps the agreement on references.* Suppose that the variables of validation and of execution agree on their references, that the positional condition holds, and that the names are distinct on both sides. When the newest variables are dropped on both sides and the two sides still name the same variables, those that stay agree on their references.
:::

```pins
MojoGrimoire.Soundness.PositionalRooted 3271819609435767860

MojoGrimoire.Soundness.PositionalRooted.start 981303105653569561

MojoGrimoire.Soundness.PositionalRooted.aligned 16236546622395170973

MojoGrimoire.Soundness.PositionalRooted.drop 16270678131812229865

MojoGrimoire.Soundness.PositionalRooted.rooted 2423204070396649636

MojoGrimoire.Soundness.find_kept_scope 8704992770574697173

MojoGrimoire.Soundness.RefFrame.exit_positional 16637808279919332352
```
