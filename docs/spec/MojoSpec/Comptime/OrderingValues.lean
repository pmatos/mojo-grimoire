import VersoManual
import MojoGrimoire.Comptime.OrderingValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Orderings that are computed: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.orderingOf? MojoGrimoire.Comptime.orderingStep
*Rule: a computed ordering.* The ordering of an operation of an `Atomic` is any
value of the type `Ordering` that is known at compile time: a member of the type,
a constant or a parameter of the function.

```
from std.atomic import Atomic, Ordering

def read[o: Ordering](a: Atomic[Int]) -> Int:
    return a.load[ordering=o]()
```

A value of another type, and one that is only known as the program runs, fit no form of the
operation: `noMatchingMethod`. The arms of a conditional do not expect a type, so
`.a if c else .b` is `caseWithoutType`.
:::

```pins

MojoGrimoire.Comptime.orderingOf? 9762611836980542626

MojoGrimoire.Comptime.orderingStep 2480511563977412071
```
