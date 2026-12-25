import VersoManual
import MojoGrimoire.Check.TableCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the table operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.tableCalls MojoGrimoire.Check.tableSig
*Definition: the operations on a table.* The methods of a dictionary or a set work on
its hash table through operations that no program can name. Each reads its
arguments and gives a value. A table is given as a list of `Int`s, a hash as
the `Int` with its bits, and a pair by its position in the list of pairs.
One more operation says whether a string is part of another, and one fails
when the function around it is instantiated.
:::

```pins
MojoGrimoire.Check.tableCalls 11182714768709432736

MojoGrimoire.Check.tableSig 9727464553859702798
```
