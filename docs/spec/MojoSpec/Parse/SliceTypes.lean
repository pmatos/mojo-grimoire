import VersoManual
import MojoGrimoire.Parse.SliceTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type Slice" =>

:::moduleDocs
:::

A `Slice` is a value that holds the start, the end and the step of a slice.
A struct that can be sliced takes one in its `__getitem__`.

:::readable MojoGrimoire.Parse.slicePartTy MojoGrimoire.Parse.sliceTy MojoGrimoire.Parse.sliceDecl MojoGrimoire.Parse.declareSlice
*Definition: the type `Slice`.* A `Slice` has the fields `start`, `end` and
`step`, each an optional $`\mathsf{Int}`. It is copied implicitly. Two are
equal when their three parts are. It is written as `Slice(1, 2, None)`, with
the text of each part. A program that uses the type declares it after its own structs.
:::

:::readable MojoGrimoire.Parse.sliceIndicesName MojoGrimoire.Parse.sliceIndicesSource
*Definition: the elements of a slice.* `s.indices(n)` gives the start, the end and the step
of the slice of a value with $`n` elements. A step that is left out is 1. A start or an end
below 0 counts from the end of the value. For a positive step both are then moved into the
range from 0 to $`n`, and for a negative one into that from -1 to $`n - 1`. A part that is left
out is the end of that range at which the slice begins or stops.
:::

:::readable MojoGrimoire.Parse.sliceParts MojoGrimoire.Parse.sliceCreation
*Definition: making a `Slice`.* `Slice(a, b, c)` takes three parts, each an
$`\mathsf{Int}`, `None` or an optional $`\mathsf{Int}`. `Slice(a, b)` takes two
$`\mathsf{Int}`s, and its step is empty. The function `slice` takes the same
arguments, and `slice(b)` has only an end. No initializer fits any other
arguments. A program that declares a function or a struct of one of these
names calls its own.
:::

:::readable MojoGrimoire.Parse.sliceArgs
*Definition: the parts of a written slice.* A written slice gives three
arguments, with `None` for each part that is not written.
:::

```pins
MojoGrimoire.Parse.slicePartTy 16651815833245194820

MojoGrimoire.Parse.sliceTy 15190849881361980038

MojoGrimoire.Parse.sliceDecl 11500404997346050874

MojoGrimoire.Parse.declareSlice 15979494659660823822

MojoGrimoire.Parse.sliceIndicesName 5852329418443373511

MojoGrimoire.Parse.sliceIndicesSource 392768998899133563

MojoGrimoire.Parse.sliceParts 14825638239055125557

MojoGrimoire.Parse.sliceCreation 14215565457728759725

MojoGrimoire.Parse.sliceArgs 13008420351651665071
```
