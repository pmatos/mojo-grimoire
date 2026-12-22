import VersoManual
import MojoGrimoire.Parse.Range
import MojoGrimoire.Parse.HiddenTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Inference of range values" =>

:::moduleDocs
:::

The library function `range` gives a value whose type follows its
arguments. A local declaration of the same name takes precedence.

:::readable MojoGrimoire.Parse.InferredPlace MojoGrimoire.Parse.TyEnv.rangeRead MojoGrimoire.Parse.InferredPlace.read (pin := MojoGrimoire.Parse.TyEnv.indexInfo) (pin := MojoGrimoire.Check.subscriptType) (pin := MojoGrimoire.Check.bindsSourceName) (pin := MojoGrimoire.Check.typeNameError) (pin := MojoGrimoire.Parse.TyEnv.collectionType)
*Subscripts.* For a range `r`, the expression `r[i]` reads
`r.__getitem__(i)`, even where a reference is expected. The type
of the receiver determines this choice. An integer result alone
could also be a list element or an integer lane. The range index
is inferred without an expected type. So is an index into a String or a
tuple. An index into a tuple that is known before the program runs names a
field (`tupleElement`).
In particular, `s[[0]]` fails to match the positional getter even in
an assignment or reference binding. When a range hides the name
`List` or `Array`, a subscript that has the form of a collection
type, such as `List[Int]`, can fail to resolve. It then supplies no
integer result to serve as a loop source.
:::

:::readable MojoGrimoire.Parse.TyEnv.rangeAnnotation MojoGrimoire.Parse.TyEnv.rangeArgOutside
*An overloaded name in a type.* A range value used to initialize a
variable or parameter whose annotation names the overloaded function
`range` remains outside the subset.
:::

:::readable MojoGrimoire.Parse.TyEnv.rangeCallOutside MojoGrimoire.Parse.rangeMemberOutside (pin := MojoGrimoire.Check.boundRangeMethod) (pin := MojoGrimoire.Check.rangeMethodBuilder)
*Other uses.* A request for a range's length, `len(r)` or
`r.__len__()`, is valid in form. Reversal and the private counts
of a strided range are outside the subset.
Other uses outside the subset include `bounds()`, which returns a tuple,
and a method used by name without a call. A malformed range call
directly inside `reversed` also remains outside the subset. The same
call in an earlier binding, or inside `len`, `iter` or `next`, keeps its
error. A name the range lacks gives `unknownAttribute`.
:::

```pins
MojoGrimoire.Check.boundRangeMethod 4997965100385643266

MojoGrimoire.Check.rangeMethodBuilder 13162397205006623860

MojoGrimoire.Parse.TyEnv.rangeRead 16963004450323990044

MojoGrimoire.Parse.TyEnv.rangeAnnotation 15162599814907718078

MojoGrimoire.Parse.TyEnv.rangeArgOutside 17753911304516521385

MojoGrimoire.Parse.TyEnv.rangeCallOutside 9573558332390005461

MojoGrimoire.Parse.rangeMemberOutside 11866424189011891957

MojoGrimoire.Parse.InferredPlace 6583239085789386852

MojoGrimoire.Parse.InferredPlace.read 16096649800362204500

MojoGrimoire.Parse.TyEnv.indexInfo 16357417819368912908

MojoGrimoire.Check.subscriptType 11575161715870603419

MojoGrimoire.Check.bindsSourceName 13531871300622531402

MojoGrimoire.Check.typeNameError 17412471109579406270

MojoGrimoire.Parse.TyEnv.collectionType 12771671595906310630
```
