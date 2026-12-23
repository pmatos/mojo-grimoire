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

:::readable MojoGrimoire.Parse.pointerMade MojoGrimoire.Parse.pointerCreation? MojoGrimoire.Parse.typedArguments MojoGrimoire.Parse.madeRoot?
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

:::readable MojoGrimoire.Parse.TyEnv.settle MojoGrimoire.Parse.TyEnv.givenAs
*Rule: the type of the result.* The type of a pointer that an expression gives
has the origins of its operands. A type written before the arguments keeps the
origin that it names, and takes the origin of the place when it names none.
:::

:::readable MojoGrimoire.Parse.offsetPlaceOf MojoGrimoire.Parse.TyEnv.pointerOperation
*Rule: operators on pointers.* `p[i]`, the sum with an offset, the difference
and the comparisons are calls of the methods of the pointer on the left.
:::

```pins
MojoGrimoire.Parse.TyEnv.located 3100834658362702852

MojoGrimoire.Parse.TyEnv.locate 10225962393179547293

MojoGrimoire.Parse.pointerMade 14902998576299473584

MojoGrimoire.Parse.pointerCreation? 5252668630060889863

MojoGrimoire.Parse.typedArguments 3499954763982152687

MojoGrimoire.Parse.madeRoot? 16447188835369939787

MojoGrimoire.Parse.TyEnv.settle 12706033925103352784

MojoGrimoire.Parse.TyEnv.givenAs 775532989968680067

MojoGrimoire.Parse.offsetPlaceOf 1355005870397756579

MojoGrimoire.Parse.TyEnv.pointerOperation 6099313455711016159

MojoGrimoire.Parse.viewMade? 6650192605868917998
```
