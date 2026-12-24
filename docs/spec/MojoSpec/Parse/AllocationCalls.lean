import VersoManual
import MojoGrimoire.Parse.AllocationCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Asking for memory" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.takenBack MojoGrimoire.Parse.allocationCreation? MojoGrimoire.Parse.allocationConversion
*Rule: taking memory back.* `Allocation(unsafe_owned_ptr=p, layout=l)` is the memory
that `unsafe_leak` left to the pointer $`p`, which must have been made with
the request $`l`. With other arguments the error is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.ownedBy? MojoGrimoire.Parse.layoutValue
*Definition: requests.* The number of places of a request is an `Int`. A number of
another type gives `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.memoryCall MojoGrimoire.Parse.memoryDecl
*Rule: the two functions.* `alloc` borrows a request and `dealloc` takes memory. The
type of the argument gives the type of the values, which may also be written in
brackets, as in `alloc[Int](l)`.
:::

```pins
MojoGrimoire.Parse.takenBack 5094021487678473563

MojoGrimoire.Parse.allocationCreation? 15611291429701124569

MojoGrimoire.Parse.allocationConversion 7900211122448557906

MojoGrimoire.Parse.ownedBy? 3066499451424120834

MojoGrimoire.Parse.layoutValue 12173476210780124101

MojoGrimoire.Parse.memoryCall 3542279314183730319

MojoGrimoire.Parse.memoryDecl 1093612165201609243
```
