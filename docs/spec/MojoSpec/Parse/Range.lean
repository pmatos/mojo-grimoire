import VersoManual
import MojoGrimoire.Parse.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Inference of range values" =>

:::moduleDocs
:::

The library function `range` gives a value whose type follows its
arguments. A local declaration of the same name takes precedence.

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
The same applies to subscript expressions, slices and explicit `__getitem__` calls.
Other uses outside the subset include `bounds()`, which returns a tuple,
`iter(r)`, `next(r)`, `r.__next__()` and a method used by name without a
call. A direct argument of `iter`, `next` or `reversed` can be a
range constructor or method called with the wrong number of arguments.
These calls remain outside the subset. A malformed call in an earlier
binding keeps its error. A name the range lacks gives `unknownAttribute`.
:::

```pins
MojoGrimoire.Check.boundRangeMethod 4435470482631976952

MojoGrimoire.Parse.TyEnv.unitRangeField 9253504287802200880

MojoGrimoire.Parse.TyEnv.rangeWriteOutside 1349884046288188825

MojoGrimoire.Parse.TyEnv.rangeAnnotation 15162599814907718078

MojoGrimoire.Parse.TyEnv.rangeArgOutside 3752646804174939917

MojoGrimoire.Parse.TyEnv.rangeCallOutside 6754336343067182954

MojoGrimoire.Parse.rangeMemberOutside 9269265250411463010
```
