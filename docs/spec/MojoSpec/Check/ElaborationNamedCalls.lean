import VersoManual
import MojoGrimoire.Check.ElaborationNamedCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Free calls and methods on whole variables" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallLive.copyDrops_places
When every argument is a named variable there is no late getter to
release a copied argument early.
:::

:::readable MojoGrimoire.Check.CallLive.checked_call
Consider a free call whose arguments name ordinary whole slots and whose parameter conventions are known. Suppose its original evaluation has an accepted type. After its operands, each dying owned input must be readable, and each input read by reference at entry must have a readable non-alias binding. With a distinct owned-slot order, its actual last-use destructions validate and retain the result type. Only the selected roots end. This covers type and flow validation, with no replacement target.
:::

:::readable MojoGrimoire.Check.CallLive.checked_method
A method on a named receiver follows the same rule, using the receiver as its first argument. Its type at the call and in the surrounding declarations must agree. A borrowed receiver survives pre-call destruction. A by-value receiver may end before entry, after its value has been captured.
:::

```pins
MojoGrimoire.Check.CallLive.checked_call 13078885314225353946

MojoGrimoire.Check.CallLive.checked_method 10260773912860969360

MojoGrimoire.Check.CallLive.copyDrops_places 16956699991171860667
```
