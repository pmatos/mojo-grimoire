import VersoManual
import MojoGrimoire.Parse.TakenEntries
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Taking the pairs out of a dictionary" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.givenByValue MojoGrimoire.Parse.TyEnv.takenEntries?
*Rule: `d.take_items()`.* It gives an iterator whose steps each move a pair out of `d`
(`MojoGrimoire.Parse.takenEntrySource`). Nothing is taken out before the first step, and pairs that no step reached
stay in `d`. The iterator points to `d`, which lives as long as it.

- To make the iterator changes `d`, so references into `d` end, and so does each step. A place that may not
  change, a value that a call or a getter gives included, is `immutablePlace`.
- It takes no argument (`arityMismatch`). Only a `Dict` has the method: a set, a counter and the dictionary of `**k`
  have none (`unknownAttribute`).
- `d` is found once, so `xs[f()].take_items()` calls `f` once.

*Example.*

```
def main() raises:
    var d: Dict[String, Int] = {"a": 1, "b": 2}
    var it = d.take_items()
    print(len(d))  # 2
    print(next(it).key)  # a
    print(d)  # {b: 2}
```
:::

```pins
MojoGrimoire.Parse.TyEnv.givenByValue 6503471263888879367

MojoGrimoire.Parse.TyEnv.takenEntries? 17756871707859279945
```
