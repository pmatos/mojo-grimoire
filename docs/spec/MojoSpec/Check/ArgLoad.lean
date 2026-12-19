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

```pins
MojoGrimoire.Check.literalArg 13054826759898262254

MojoGrimoire.Check.literalArg_other 4139703810824957820

MojoGrimoire.Check.sizeOf_literalArg_le 9056138002528945693

MojoGrimoire.Check.argChecked 11164106242054620853

MojoGrimoire.Check.argChecked_place 9422944053843134848

MojoGrimoire.Check.argChecked_other 14039173900352866912

MojoGrimoire.Check.sizeOf_argChecked_le 18093830912652741232

MojoGrimoire.Check.argLoadOf 6129919774934818117

MojoGrimoire.Check.literalStands 13867636975201896988

MojoGrimoire.Check.elemArg 7775177526489432519

MojoGrimoire.Check.sizeOf_elemArg_le 6928046913348047869

MojoGrimoire.Check.passedArg 1996442290571591158

MojoGrimoire.Check.sizeOf_passedArg_le 8333780943234820879

MojoGrimoire.Check.lex_of_le 14854350418750111388
```
