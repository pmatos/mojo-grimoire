import VersoManual
import MojoGrimoire.Comptime.Construct
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constructing values with a choice of initializers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.initOpen MojoGrimoire.Comptime.constructed
*Rule: the choice of an initializer.* An initializer may have parameters in brackets of
its own: `def __init__[T: Writable](out self, x: T)`. A call of the struct chooses
among all its initializers, and the one that `@fieldwise_init` gives, as a call of
a function chooses among its declarations (`chosenRival`). `S.__init__[Int](3)` gives values
in brackets. Whatever makes the call unfit, such as a missing argument, a bound that
a type lacks or a claim that does not hold, it is `noMatchingInit`. `S(copy=x)`
copies `x` when no initializer has a parameter of this name.
:::

:::readable MojoGrimoire.Comptime.initParams MojoGrimoire.Comptime.constructOpen
*Rule: constructing a struct with parameters.* `Box[Int](1)` constructs a
value of the instance `Box[Int]`. In `Box(1)` the parameters come from the
arguments, by the first initializer that they fit. When none fits, it is
`noMatchingInit`. The initializers of that instance then compete as above.
:::

```pins
MojoGrimoire.Comptime.initOpen 13592783959525623863

MojoGrimoire.Comptime.constructed 4225638143881691480

MojoGrimoire.Comptime.initParams 10998478855249267369

MojoGrimoire.Comptime.constructOpen 12105788567510071241
```
