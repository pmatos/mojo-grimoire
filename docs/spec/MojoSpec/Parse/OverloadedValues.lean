import VersoManual
import MojoGrimoire.Parse.OverloadedValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Overloaded functions as values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.overloadCopy MojoGrimoire.Parse.withOverloadedValues
*Rule: one of several functions by the type expected.* When several functions have the name `f`, the type expected
of `f` says which of them it is, also for one with `*xs`, with `**k`, with a `ref` parameter or with a reference as its result:

```
def f(*xs: Int) -> Int:
    return len(xs)

def f(*xs: String) -> Int:
    return 0

def main():
    var g: def(*Int) thin -> Int = f
    print(g(1, 2))
```

A call of the value runs the function that was chosen, and the arguments do not choose again.
:::

```pins
MojoGrimoire.Parse.overloadCopy 1578843417700003333

MojoGrimoire.Parse.withOverloadedValues 13116729411891487598
```
