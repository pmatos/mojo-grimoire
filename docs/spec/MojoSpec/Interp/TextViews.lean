import VersoManual
import MojoGrimoire.Interp.TextViews
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values of views of a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.viewValue MojoGrimoire.Interp.itemOf MojoGrimoire.Interp.sliceOfText MojoGrimoire.Interp.boundValues
*Rule: taking a view.* The operation reads the text once its arguments are evaluated. A
position that names no part stops the program with an index out of bounds.
:::

:::readable MojoGrimoire.Interp.viewResult
*Rule: the result.* A view is a value of its own. The text that it shows cannot
change while the view is used, since a change of the text ends the use of its views.
:::

```pins

MojoGrimoire.Interp.viewValue 8360738866469780059

MojoGrimoire.Interp.itemOf 6803028584638033604

MojoGrimoire.Interp.sliceOfText 4201210750783504413

MojoGrimoire.Interp.boundValues 2803743618123766804

MojoGrimoire.Interp.viewResult 8283962938677809169
```
