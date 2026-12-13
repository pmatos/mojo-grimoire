import VersoManual
import MojoGrimoire.Parse.Slices
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of slices" =>

:::moduleDocs
:::

A slice is written `p[a:b]` or `p[a:b:c]`, where each part may be left
out. It is read as the call that it makes.

:::readable MojoGrimoire.Parse.writtenPart MojoGrimoire.Parse.boundMark MojoGrimoire.Parse.sliceCall
*Definition: the call of a slice.* A part written as the literal `None`
counts as not written. A start or an end written as a list literal is
recorded as one. The call takes the written parts, in order, and its name
records which parts are written.
:::

:::readable MojoGrimoire.Parse.retypeParts MojoGrimoire.Parse.retype MojoGrimoire.Parse.sliceName
*Definition: parts of type `None`.* Once the types of the written parts
are known, the name of the slice records which of them have the type
`None`, because such a part counts as omitted when the getter is chosen.
A list literal stays recorded as one.
:::

:::readable MojoGrimoire.Parse.sliceStore
*Definition: assigning to a slice.* An assignment or an augmented
assignment to a slice is no valid statement. It is read as a call with
the parts of the slice and without the assigned value, which takes no
part in the error that it reports.
:::

```pins
MojoGrimoire.Parse.writtenPart 14117827405566646160

MojoGrimoire.Parse.boundMark 15826107652434620329

MojoGrimoire.Parse.sliceCall 11939903439959884038

MojoGrimoire.Parse.retypeParts 6975555207499148615

MojoGrimoire.Parse.retype 13292527354512747583

MojoGrimoire.Parse.sliceName 17980579005931279002

MojoGrimoire.Parse.sliceStore 3526592438233266472
```
