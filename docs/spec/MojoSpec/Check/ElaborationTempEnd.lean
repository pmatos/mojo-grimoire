import VersoManual
import MojoGrimoire.Check.ElaborationTempEnd
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Filling and ending a generated origin cell" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.RootCleanup.issued_distinct MojoGrimoire.Check.RootCleanup.issued_visible
Starting with an empty list of cells, the issued numbers are distinct. Each newly declared temporary is the visible blank slot of its issued type.
:::

:::readable MojoGrimoire.Check.RootCleanup.temp_evaluation MojoGrimoire.Check.RootCleanup.issued_fill_end
An expression may change other variables while producing the required type for a generated temporary. If it preserves this cell’s binding, filling the cell and immediately ending it in type or flow validation succeeds. The exact final record is vacant with one whole-value move.
:::

```pins
MojoGrimoire.Check.RootCleanup.issued_distinct 13055273207773048183

MojoGrimoire.Check.RootCleanup.issued_visible 7577891260905501779

MojoGrimoire.Check.RootCleanup.temp_evaluation 14342265350830336185

MojoGrimoire.Check.RootCleanup.issued_fill_end 16804017849504130410
```
