import VersoManual
import MojoGrimoire.Parse.AllocationCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Asking for memory" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.keyedMark MojoGrimoire.Parse.ownerCreation? MojoGrimoire.Parse.keyedOwner MojoGrimoire.Parse.ownerConversion MojoGrimoire.Parse.ownerOf?
*Rule: owners made by keyword.* `Allocation(unsafe_owned_ptr=p, layout=l)` is the memory
that `unsafe_leak` left to the pointer $`p`, which must have been made with
the request $`l`. `ThinAllocation(unsafe_owned_ptr=p)` needs no request.
`OwnedPointer` has the three forms of the section on single owners. With other
arguments the error is `noMatchingInit`. The type of the values comes from the arguments, or
stands in brackets before them, and then the two must agree.
:::

:::readable MojoGrimoire.Parse.emptyPlace?
*Rule: a place with no value.* `MaybeUninit[T]()` makes a place for a value of the type $`T` with none in it,
and `MaybeUninit[T](x)` one that holds $`x`.
:::

:::readable MojoGrimoire.Parse.ownedBy? MojoGrimoire.Parse.layoutValue
*Definition: requests.* The number of places of a request is an `Int`. A number of
another type gives `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.memoryView
*Rule: all the places as a view.* `p.unsafe_span()` of an `Allocation` is a view of its places, from the first one, as
many as were asked for.
:::

:::readable MojoGrimoire.Parse.memoryCall MojoGrimoire.Parse.memoryDecl
*Rule: the two functions.* `alloc` borrows a request and `dealloc` takes memory. The
type of the argument gives the type of the values, which may also be written in
brackets, as in `alloc[Int](l)`.
:::

```pins
MojoGrimoire.Parse.ownedBy? 3066499451424120834

MojoGrimoire.Parse.layoutValue 12173476210780124101

MojoGrimoire.Parse.memoryCall 3542279314183730319

MojoGrimoire.Parse.memoryDecl 1093612165201609243

MojoGrimoire.Parse.keyedMark 4304846220555316189

MojoGrimoire.Parse.ownerCreation? 14378866352812907050

MojoGrimoire.Parse.keyedOwner 8470924878025568700

MojoGrimoire.Parse.ownerConversion 11364364139957575133

MojoGrimoire.Parse.ownerOf? 17201442193624336408

MojoGrimoire.Parse.emptyPlace? 9770926779486233176

MojoGrimoire.Parse.memoryView 12538404884137533582
```
