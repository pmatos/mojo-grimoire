import VersoManual
import MojoGrimoire.Comptime.Operators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operators with parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.isOpenMethod MojoGrimoire.Comptime.operatorChoice
*Rule: the declaration that an operator runs.* The method of an operator may have
several declarations, and each may have parameters in brackets, as in
`def __add__[T: Intable](self, o: T)`. Of these the operator runs the one that fits its
operands best, as a call of the method by name does (`chosenRival`). The operands give
the parameters their values.
:::

:::readable MojoGrimoire.Comptime.operatorStep MojoGrimoire.Comptime.operatorMisfit
*Rule: the direction of an operator.* `a + b` runs the method `__add__` of `a` when one
declaration of it fits best. Otherwise it runs the method `__radd__` of `b` in the same
way, and `a` is still evaluated before `b`. When neither fits, the error is that of
`a`: `typeMismatch` where `__add__` has one declaration, `noMatchingMethod` where none
of several fits, and `ambiguousCall` where several fit equally well.
:::

:::readable MojoGrimoire.Comptime.inPlaceStep
*Rule: operators that store.* `p += e` runs the declaration of `__iadd__` that fits
best, and has no other direction. A place that may not change does not make a
declaration unfit: it is `immutablePlace`.
:::

```pins

MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.operatorChoice 3034681141698356697

MojoGrimoire.Comptime.operatorStep 7056240755939372799

MojoGrimoire.Comptime.operatorMisfit 10123813982163407332

MojoGrimoire.Comptime.inPlaceStep 12560255933461442582
```
