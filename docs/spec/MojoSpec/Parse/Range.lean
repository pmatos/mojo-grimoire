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
is inferred without an expected type. When a range hides the name
`List` or `Array`, a subscript that has the form of a collection
type, such as `List[Int]`, can fail to resolve. It then supplies no
integer result to serve as a loop source.
:::

:::readable MojoGrimoire.Parse.TyEnv.unitRangeField MojoGrimoire.Parse.TyEnv.rangeWriteOutside MojoGrimoire.Parse.TyEnv.rangeAnnotation MojoGrimoire.Parse.TyEnv.rangeArgOutside
*Access to fields.* The subset admits reads of the fields of all
three forms. For the one- and two-argument forms it leaves out
writes and references to individual fields, including passing one
to a `mut` or `ref` parameter. An ordinary read is allowed even
when the callee borrows the value. A reference to the range itself can
replace it with another value of the same type. A range value used
to initialize a variable or parameter whose annotation names the
overloaded function `range` remains outside the subset.
:::

:::readable MojoGrimoire.Parse.TyEnv.rangeCallOutside MojoGrimoire.Parse.rangeMemberOutside (pin := MojoGrimoire.Check.boundRangeMethod)
*Other uses.* Length and reversal of a range are outside the subset,
including the calls by method name and the counts of a strided range.
Other uses outside the subset include `bounds()`, which returns a tuple,
and a method used by name without a call. A malformed range call
directly inside `reversed` also remains outside the subset. The same
call in an earlier binding, or inside `iter` or `next`, keeps its
error. A name the range lacks gives `unknownAttribute`.
:::

```pins
MojoGrimoire.Check.boundRangeMethod 5646429343656854476

MojoGrimoire.Parse.TyEnv.rangeRead 17934322285161949598

MojoGrimoire.Parse.TyEnv.unitRangeField 17869607168121762714

MojoGrimoire.Parse.TyEnv.rangeWriteOutside 1349884046288188825

MojoGrimoire.Parse.TyEnv.rangeAnnotation 15162599814907718078

MojoGrimoire.Parse.TyEnv.rangeArgOutside 476553505891221697

MojoGrimoire.Parse.TyEnv.rangeCallOutside 6016598648079759401

MojoGrimoire.Parse.rangeMemberOutside 6022382489547400401

MojoGrimoire.Parse.InferredPlace 6583239085789386852

MojoGrimoire.Parse.InferredPlace.read 5892124387374544180

MojoGrimoire.Parse.TyEnv.indexInfo 16357417819368912908

MojoGrimoire.Check.subscriptType 15978025323898062930

MojoGrimoire.Check.bindsSourceName 13531871300622531402

MojoGrimoire.Check.typeNameError 17412471109579406270

MojoGrimoire.Parse.TyEnv.collectionType 13862246631360592712
```
