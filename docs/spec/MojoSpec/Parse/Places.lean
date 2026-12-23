import VersoManual
import MojoGrimoire.Parse.Places
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The place of a call: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.placeFunction MojoGrimoire.Parse.placeColumns MojoGrimoire.Parse.PlaceWalk MojoGrimoire.Parse.placeCalls
*Rule: the place of a call.* `source_location()` of `std.reflection` gives the
place of the call itself: its line, and the column of its `(`, both counted from
1. In a constant and in a default value it has no place, and both are 0:

```
from std.reflection import source_location

comptime nowhere = source_location()

def main():
    print(nowhere.line(), source_location().line())
```

This program prints `0 6`.
:::

```pins
```
