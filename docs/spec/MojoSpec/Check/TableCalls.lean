import VersoManual
import MojoGrimoire.Check.TableCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the table operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.tableCalls MojoGrimoire.Check.tableSig
*Definition: the operations on a table.* The methods of a dictionary work on
its hash table through operations that no program can name. Each reads its
arguments and gives a value. A table is given as a list of `Int`s, a hash as
the `Int` with its bits, and a pair by its position in the list of pairs.
:::

```pins

MojoGrimoire.Check.tableCalls 18052196947796821880

MojoGrimoire.Check.tableSig 8378021786038743784
```
