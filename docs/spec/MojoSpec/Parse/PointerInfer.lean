import VersoManual
import MojoGrimoire.Parse.PointerInfer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of pointers" =>

:::moduleDocs
:::

The type of a pointer is found from the place that it is made of and from the
variables in scope.

:::readable MojoGrimoire.Parse.TyEnv.located MojoGrimoire.Parse.TyEnv.locate
*Definition: the places of the variables.* A variable is its own place, and a
name bound with `ref` stands for the places that it is bound to.
:::

:::readable MojoGrimoire.Parse.pointerMade MojoGrimoire.Parse.pointerCreation? MojoGrimoire.Parse.typedArguments
*Rule: `Pointer(to=e)`.* When `e` is a place, the pointer points to it.
Otherwise a hidden variable holds the value of `e`, and the pointer points to
that. Any other arguments fit no initializer, `noMatchingInit`. A program's own
declaration or variable of the name `Pointer` hides the library's type.
`Pointer[T, o](unsafe_from_address=n)` makes a pointer of an address. Without an
origin in the type it fits no initializer.
:::

:::readable MojoGrimoire.Parse.viewMade?
*Rule: a view of what a pointer points to.* `Span(unsafe_ptr=p, length=n)` makes a view of the $`n` values
from the target of the pointer `p` on. A program's own declaration or variable of the name `Span`
hides the library's.
:::

:::readable MojoGrimoire.Parse.TyEnv.elementOrigins MojoGrimoire.Parse.TyEnv.anyView MojoGrimoire.Parse.TyEnv.settle MojoGrimoire.Parse.TyEnv.givenAs
*Rule: the type of the result.* The type of a pointer that an expression gives
has the origins of its operands. A type written before the arguments keeps the
origin that it names, and takes the origin of the place when it names none. A list literal
of pointers for a parameter of the type `List[Pointer[T, o]]` or `Array[Pointer[T, o], n]` takes its origin from
its elements. A variable that is made of a view of any origin has that origin in its type.
:::

:::readable MojoGrimoire.Parse.TyEnv.heldElement MojoGrimoire.Parse.TyEnv.heldTexts
*Rule: a view in a tuple.* The type of a tuple or of an optional value that holds a
view names the origin of the view, as the type of a pointer names its own. So does that of a
list or an array of views, and of a literal that holds such a list. `List(e)` holds views of what those of `e` show.
:::

:::readable MojoGrimoire.Parse.TyEnv.heldTogether
*Rule: views that stand together.* The views in one literal in braces, or among the arguments of `Set`, all have the
type that names what any of them shows.
:::

:::readable MojoGrimoire.Parse.offsetPlaceOf MojoGrimoire.Parse.TyEnv.pointerOperation
*Rule: operators on pointers.* `p[i]`, the sum with an offset, the difference
and the comparisons are calls of the methods of the pointer on the left. The offset of `p + n` is a
number of any integer type, as an index is, and so is that of `p.unsafe_offset(n)`. There is no
`p - n` and no `p += n`.
:::

```pins
MojoGrimoire.Parse.TyEnv.heldTogether 14974163907228278328

MojoGrimoire.Parse.TyEnv.located 3100834658362702852

MojoGrimoire.Parse.TyEnv.locate 10225962393179547293

MojoGrimoire.Parse.pointerMade 5772224279151514709

MojoGrimoire.Parse.pointerCreation? 9778464430002917539

MojoGrimoire.Parse.typedArguments 11258981635225136121

MojoGrimoire.Parse.TyEnv.settle 15684454941626989541

MojoGrimoire.Parse.TyEnv.givenAs 17200128707390930247

MojoGrimoire.Parse.offsetPlaceOf 1355005870397756579

MojoGrimoire.Parse.TyEnv.pointerOperation 15076807029288245216

MojoGrimoire.Parse.viewMade? 6650192605868917998

MojoGrimoire.Parse.TyEnv.elementOrigins 3246458593323733076

MojoGrimoire.Parse.TyEnv.heldElement 4017233749225777902

MojoGrimoire.Parse.TyEnv.heldTexts 8422358412828177884

MojoGrimoire.Parse.TyEnv.anyView 985471088527449148
```
