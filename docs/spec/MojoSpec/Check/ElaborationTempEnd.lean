import VersoManual
import MojoGrimoire.Check.ElaborationTempEnd
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Filling and ending a generated origin cell" =>

:::moduleDocs (fingerprint := "6102030529658602416")
:::

:::readable MojoGrimoire.Check.RootCleanup.issued_distinct MojoGrimoire.Check.RootCleanup.issued_visible (fingerprint := "16904992733042447363")
Starting with an empty list of cells, the issued numbers are distinct. Each newly declared temporary is the visible blank slot of its issued type.
:::

:::readable MojoGrimoire.Check.RootCleanup.temp_evaluation MojoGrimoire.Check.RootCleanup.issued_fill_end (fingerprint := "10672297798556013484")
An expression may change other variables while producing the required type for a generated temporary. If it preserves this cell’s binding, filling the cell and immediately ending it in type or flow validation succeeds. The exact final record is vacant with one whole-value move.
:::
