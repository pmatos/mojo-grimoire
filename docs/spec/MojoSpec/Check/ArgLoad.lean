import VersoManual
import MojoGrimoire.Check.ArgLoad
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "How a call obtains an argument" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.literalArg MojoGrimoire.Check.literalArg_other MojoGrimoire.Check.sizeOf_literalArg_le MojoGrimoire.Check.argChecked MojoGrimoire.Check.argChecked_place MojoGrimoire.Check.argChecked_other MojoGrimoire.Check.sizeOf_argChecked_le
A call argument that the explicit form wrapped in the drops its literal build makes is checked as the literal itself. An operand of a literal, and a subscript's index, keep their own check with their drops, since no call reads their operation's arguments after them.
:::

:::readable MojoGrimoire.Check.lateList
A list literal that fills a hidden variable for a call is made once every argument is evaluated, as one that fills none is.
:::

:::readable MojoGrimoire.Check.elemArg MojoGrimoire.Check.sizeOf_elemArg_le MojoGrimoire.Check.passedArg MojoGrimoire.Check.sizeOf_passedArg_le MojoGrimoire.Check.lex_of_le
*Definition: an element of an `Int` passed `mut`.* Passed `mut`, an
element of an $`\mathsf{Int}` read late is checked with the getter in its
index bare of its drops: once the call is done, the element's store reads
the index again, calls the getter again, and only then destroys what the
getter last uses. Passed otherwise, it is checked as it is. Neither makes
the argument larger, so the check of an argument ends.
:::

:::readable MojoGrimoire.Check.argLoadOf MojoGrimoire.Check.literalStands
*Definition: the literal that a subscript assignment assigns.* In `q[i] = [...]` the literal is built as it is evaluated, before the index is read, as the value of a declaration is. A literal among its elements is built in its turn, at any depth. In `q.__setitem__(i, [...])` the literal is an argument like any other, built once every argument is evaluated.
:::

:::readable MojoGrimoire.Check.typeGetter
*Rule: the type of a subscript read late.* The type of an operand that is
a late getter's call is found before the operation is matched. In the
tier of copies the copies that the match of the getter makes wait for the match of the
operation, unless the subscript is read at once. That the getter raises
where nothing may is not reported yet.
:::

```pins
MojoGrimoire.Check.literalArg 1066381450948370679

MojoGrimoire.Check.literalArg_other 4139703810824957820

MojoGrimoire.Check.sizeOf_literalArg_le 9056138002528945693

MojoGrimoire.Check.argChecked 4389576102147144336

MojoGrimoire.Check.argChecked_place 9422944053843134848

MojoGrimoire.Check.argChecked_other 14039173900352866912

MojoGrimoire.Check.sizeOf_argChecked_le 18093830912652741232

MojoGrimoire.Check.argLoadOf 10227373453692557546

MojoGrimoire.Check.literalStands 3549052730861168752

MojoGrimoire.Check.lateList 12158261210194609764

MojoGrimoire.Check.elemArg 16259158457494300781

MojoGrimoire.Check.sizeOf_elemArg_le 6928046913348047869

MojoGrimoire.Check.passedArg 7553147677385529855

MojoGrimoire.Check.sizeOf_passedArg_le 8333780943234820879

MojoGrimoire.Check.lex_of_le 14854350418750111388

MojoGrimoire.Check.typeGetter 15476553100187671001
```
