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

:::readable MojoGrimoire.Interp.cutLimit MojoGrimoire.Interp.cutText MojoGrimoire.Interp.pieceValues
*Rule: cutting a text.* The parts are those of the text when the operation runs, in a new
list. A limit of -1 is none, and a lower one stops the program.
:::

:::readable MojoGrimoire.Interp.firstPart MojoGrimoire.Interp.iterValue
*Rule: iterators.* An iterator holds the text that is left. Taking a part gives its first
part, or its last one for an iterator that goes backwards, and leaves the rest. When nothing is
left, `next(it)` raises `StopIteration` and `it.next()` gives an empty `Optional`.
:::

:::readable MojoGrimoire.Interp.viewResult
*Rule: the result.* A view is a value of its own. The text that it shows cannot
change while the view is used, since a change of the text ends the use of its views.
:::

:::readable MojoGrimoire.Interp.characterValue
*Definition: the value of a character.* A character holds its number, so `Codepoint.from_u32(n)` is empty for a
number that no character has.
:::

```pins

MojoGrimoire.Interp.viewValue 17078844385583856392

MojoGrimoire.Interp.itemOf 6803028584638033604

MojoGrimoire.Interp.sliceOfText 4201210750783504413

MojoGrimoire.Interp.boundValues 2803743618123766804

MojoGrimoire.Interp.viewResult 1267450666449392805

MojoGrimoire.Interp.cutLimit 5000457132288497547

MojoGrimoire.Interp.cutText 2918098621908151387

MojoGrimoire.Interp.pieceValues 4927190192902750006

MojoGrimoire.Interp.firstPart 5539502307739507562

MojoGrimoire.Interp.iterValue 12698016873130467911

MojoGrimoire.Interp.characterValue 9673311652368065854
```
