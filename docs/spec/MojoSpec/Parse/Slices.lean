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

:::readable MojoGrimoire.Parse.convertedView
*Definition: a list that is assigned to a view.* Where a variable `v` holds a view, `v = xs` for a
list `xs` converts the list, and the result is the slice of its whole. Since the conversion
has a rule of its own, it differs from the slice `v = xs[:]` in its start, which is `None`.
:::

:::readable MojoGrimoire.Parse.sliceMaker MojoGrimoire.Parse.sliceIndex MojoGrimoire.Parse.keywordSlice
*Definition: a slice as one of several indices.* In `p[a:b, i]` and `p[k=a:b]` the slice is
one argument of the getter, the `Slice` with its parts.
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
MojoGrimoire.Parse.convertedView 16886892887565559587

MojoGrimoire.Parse.sliceMaker 11860638024592574707

MojoGrimoire.Parse.sliceIndex 4717502331711888960

MojoGrimoire.Parse.keywordSlice 17690475919579833038

MojoGrimoire.Parse.writtenPart 13054333554901004480

MojoGrimoire.Parse.boundMark 4611781066781454496

MojoGrimoire.Parse.sliceCall 16823463268748017918

MojoGrimoire.Parse.retypeParts 17983298165332254145

MojoGrimoire.Parse.retype 3363265554646811528

MojoGrimoire.Parse.sliceName 12719100667860374639
```
