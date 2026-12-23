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
*Definition: the types of the parts.* Once the types of the written parts
are known, the name of the slice records which of them have the type
`None`, because such a part counts as omitted when the getter is chosen, and
which are optional integers. An optional integer as the step, and a number
of a type other than $`\mathsf{Int}` as the start or the end, are recorded as
parts that no getter takes, as a list literal is.
:::

```pins
MojoGrimoire.Parse.writtenPart 10291299914179388839

MojoGrimoire.Parse.boundMark 17059613207121228874

MojoGrimoire.Parse.sliceCall 11939903439959884038

MojoGrimoire.Parse.retypeParts 9991033691835608285

MojoGrimoire.Parse.retype 13292527354512747583

MojoGrimoire.Parse.sliceName 17980579005931279002
```
