import VersoManual
import MojoGrimoire.Soundness.RefOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "References point into their origins" =>

:::moduleDocs
:::

Validation gives each `ref` binding its origins, the places it may point into. Here a reference is a variable bound with `ref`: a `ref` or `mut` parameter is not one, and an origin may be such a parameter. Execution binds it to one reference. The two agree when that reference lies at one of the origins. The agreement holds where a function starts, a `ref` binding keeps it, and under it a located place lies at one of the places that validation says it may be. A reference that may point into a temporary is left out, because its origins leave the temporary out. The agreement says where a reference points and not that a value is there, since a list may shrink under a reference that is no longer used.

:::readable MojoGrimoire.Soundness.RefFrame
*Definition: agreement on references.* The variables of validation and of execution agree on their references when each origin starts from a variable in scope that is no reference, and each reference that may not point into a temporary is bound to a reference that lies at one of its origins.
:::

:::readable MojoGrimoire.Soundness.RefFrame.start
Where no variable is a reference, as at the start of a function, the agreement holds.
:::

:::readable MojoGrimoire.Soundness.placeRef_origins
*Theorem: references point into their origins.* Under the agreement, every reference that locating a place gives lies at one of the places that validation says the place may be, unless the place is reached through a reference that may point into a temporary.
:::

:::readable MojoGrimoire.Soundness.RefFrame.aligned MojoGrimoire.Soundness.RefFrame.push
The agreement depends only on the names, the types and the access of the variables, and not on which of their parts are initialized. A new variable of a fresh name keeps it. If the new variable is a reference, its origins must start from variables in scope that are no references, and it must be bound to a reference at one of them unless it may point into a temporary.
:::

:::readable MojoGrimoire.Soundness.execRef_ok MojoGrimoire.Soundness.execRef_var
Executing a binding of `ref` to a place adds one variable, which the function does not own, bound to a reference that locating the place gives. When the place is a bound variable, the binding is never stuck. It binds the new name to the variable's own reference and changes nothing else, or runs out of fuel or stack.
:::

:::readable MojoGrimoire.Soundness.refDecl_frame MojoGrimoire.Soundness.refFields_frame
A valid binding of `ref` to a place, once executed, keeps the agreement, provided that validating the indices of the place keeps the names, types and access of the variables. A place of fields alone has no index, so for it this always holds.
:::

```pins
MojoGrimoire.Soundness.RefFrame 10146020891100416345

MojoGrimoire.Soundness.RefFrame.start 6729842749391033551

MojoGrimoire.Soundness.placeRef_origins 14933799568191689176

MojoGrimoire.Soundness.RefFrame.aligned 11758116731785105926

MojoGrimoire.Soundness.RefFrame.push 3014150242679361870

MojoGrimoire.Soundness.execRef_ok 16484428105041446138

MojoGrimoire.Soundness.execRef_var 12580028997076394977

MojoGrimoire.Soundness.refDecl_frame 4067225894836871588

MojoGrimoire.Soundness.refFields_frame 4265322480994236239
```
