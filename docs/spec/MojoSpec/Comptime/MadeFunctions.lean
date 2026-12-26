import VersoManual
import MojoGrimoire.Comptime.MadeFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constants that hold structs: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.holdsMade MojoGrimoire.Comptime.settledConstant
*Rule: a constant that holds values.* A dictionary, a set or a list may be a constant, and so
a default value:

```
comptime sizes: Dict[String, Int] = {"small": 1, "large": 9}

def area(side: Int, known: Dict[String, Int] = {"small": 1}) -> Int:
    return side * known.get("small").value()
```

Each use of it, by `materialize` or by a call that leaves out the argument, gives
a new value with the same entries, which a loop visits in the order in which their
keys were first stored. Its elements may be values of the program's own structs. A use runs no
initializer of theirs: neither the one that made them, nor one that copies or moves them.
:::

```pins
MojoGrimoire.Comptime.holdsMade 5966986385682387508

MojoGrimoire.Comptime.settledConstant 17471553156292748430
```
