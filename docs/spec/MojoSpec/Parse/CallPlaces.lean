import VersoManual
import MojoGrimoire.Parse.CallPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The place of the caller: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.callerPlaces MojoGrimoire.Parse.callerFunction MojoGrimoire.Parse.callerParameters MojoGrimoire.Parse.PlacedCall MojoGrimoire.Parse.openingColumns
*Rule: `call_location`.* In a function with the decorator `@inline(.always)` or
`@inline(.nodebug)`, `call_location()` is the place in the text of the call that
runs it: its line, and the column of its `(`, both counted from 1. An operator
that calls such a method has the place of the operator. With `inline_count=k`
it is the place $`k` calls further out, when those are such functions
too, and with `inline_count=0` its own:

```
from std.reflection import call_location

@inline(.always)
def place() -> Int:
    return call_location().line()

def main():
    print(place())  # 8
```

A call that a constant or a default value makes has the line 0 and the column 0.
In a function that is not always inlined, or that is used as a value,
`call_location()` has no meaning here.
:::

:::readable MojoGrimoire.Parse.standings MojoGrimoire.Parse.Standing MojoGrimoire.Parse.StandingWalk
*Definition: where a token stands.* A token belongs to the innermost function whose
body holds it. One in the header of a function or in the value of a constant is
read when the program is made, so a call there has no place.
:::

:::readable MojoGrimoire.Parse.alwaysInlined MojoGrimoire.Parse.decoratorLines MojoGrimoire.Parse.bracketSpan
*Definition: always inlined.* The decorators of a function are the lines that start
with `@` right before its `def`.
:::

```pins
```
