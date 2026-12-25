import VersoManual
import MojoGrimoire.Comptime.LibraryConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constants of library types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.holdsOwn MojoGrimoire.Comptime.LibraryParts MojoGrimoire.Comptime.addedEntries? MojoGrimoire.Comptime.libraryParts?
*Rule: a constant that holds values.* A dictionary, a set, a variant, a static
tuple or a vector may be a constant, and so a default value:

```
comptime sizes: Dict[String, Int] = {"small": 1, "large": 9}

def area(side: Int, known: Dict[String, Int] = {"small": 1}) -> Int:
    return side * known.get("small").value()
```

Each use of it, by `materialize` or by a call that leaves out the argument, gives
a new value with the same entries, which a loop visits in the order in which their
keys were first stored. A dictionary stands as its
keys and values, a set and a static tuple as their elements, a variant as the one value
that it holds, and a vector as its lanes.

*Note.* One that holds a value of a struct of the program, or an entry with such
a key, has no meaning here (`holdsOwn`).
:::

```pins
MojoGrimoire.Comptime.holdsOwn 1485882845982391494

MojoGrimoire.Comptime.LibraryParts 8016590223130895808

MojoGrimoire.Comptime.libraryParts? 4721145145101129682

MojoGrimoire.Comptime.addedEntries? 1698948602467340317
```
