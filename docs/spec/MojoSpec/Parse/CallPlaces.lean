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
runs it: its line, and the column of its `(`, both counted from 1, the column in bytes. An operator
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

Functions that share a name may differ in whether they ask, and `Z(…)` is the call of an
initializer of `Z`. `call_location` takes no argument in brackets by place: `arityMismatch`.
An initializer that the language itself may call, to copy, to convert or to make a default
value, has no such place here.

A call that a constant or a default value makes has the line 0 and the column 0, and so
has `call_location()` in a default value. In a function that is not always inlined, as in `main`,
`call_location()` gives a place, but which one has no meaning here. In a function
that is used as a value it has none at all.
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

MojoGrimoire.Parse.callerPlaces 16031831689878351171

MojoGrimoire.Parse.callerFunction 1017375518831148422

MojoGrimoire.Parse.callerParameters 11479998860866353060

MojoGrimoire.Parse.PlacedCall 4311213075121088767

MojoGrimoire.Parse.openingColumns 1463025980995781246

MojoGrimoire.Parse.standings 14689108066447982148

MojoGrimoire.Parse.Standing 9503283392089037175

MojoGrimoire.Parse.StandingWalk 12389602136080365754

MojoGrimoire.Parse.alwaysInlined 6899538892452631766

MojoGrimoire.Parse.decoratorLines 16693281465825072295

MojoGrimoire.Parse.bracketSpan 18272820916242379789
```
