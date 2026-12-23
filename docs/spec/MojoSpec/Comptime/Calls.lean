import VersoManual
import MojoGrimoire.Comptime.Calls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that name a declaration with parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.construct MojoGrimoire.Comptime.initParams MojoGrimoire.Comptime.firstOf MojoGrimoire.Comptime.constructOpen
*Rule: constructing a struct with parameters.* `Box[Int](1)` constructs a
value of the instance `Box[Int]`. In `Box(1)` the parameters come from the
arguments, by the first initializer that they fit. When none fits, it is
`noMatchingInit`. The arguments of an array's type are its elements, unless
one is given by name.
:::

:::readable MojoGrimoire.Comptime.candidates MojoGrimoire.Comptime.Name.mentions MojoGrimoire.Comptime.callOpen
*Rule: calling a function with parameters.* A call runs the instance that its
parameters name. Of several functions with one name it runs the first whose
parameters and claims fit, and it is `ambiguousCall` when two with the same
parameters do. An argument of the wrong type is reported before a parameter
that has no value, and before a claim that does not hold.
:::

:::readable MojoGrimoire.Comptime.methodOpen
*Rule: calling a method with parameters.* A method may have parameters of its own,
after those of its struct: `p.m[3](x)`. Those that the brackets leave open come
from the arguments, as for a function.
:::

:::readable MojoGrimoire.Comptime.isOpenClosure MojoGrimoire.Comptime.callValueAt
*Rule: calling a value.* A call of a value runs the function that it is, or the
`__call__` of its type. A closure with parameters in brackets takes them where it
is called: `f[3](x)`.
:::

```pins

MojoGrimoire.Comptime.construct 2405171770962575543

MojoGrimoire.Comptime.initParams 10998478855249267369

MojoGrimoire.Comptime.firstOf 70696862025112287

MojoGrimoire.Comptime.constructOpen 18117110904650253537

MojoGrimoire.Comptime.candidates 5230888744865368244

MojoGrimoire.Comptime.Name.mentions 671269062050386370

MojoGrimoire.Comptime.callOpen 17931863043088207640

MojoGrimoire.Comptime.methodOpen 7402734268253135625

MojoGrimoire.Comptime.isOpenClosure 15534344439051616240

MojoGrimoire.Comptime.callValueAt 10209841830566074273
```
