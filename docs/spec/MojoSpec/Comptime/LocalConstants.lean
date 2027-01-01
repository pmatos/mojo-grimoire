import VersoManual
import MojoGrimoire.Comptime.LocalConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constants of a block: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.addFamily MojoGrimoire.Comptime.localConstant MojoGrimoire.Comptime.familyChecks
*Rule: a constant with parameters in a block.* `comptime M[n: Int]: T where c = e`
in a block is one constant for each `n`, as at the top level, and `e` may name the
constants and the parameters around it. It is checked where it stands, for all
values of `n`, though nothing uses it. A variable of the running program in it is
`valueAsType`.
:::

:::readable MojoGrimoire.Comptime.checkUnpacked
*Rule: constants from a tuple.* In `comptime a, (b, _) = e` the value must be a tuple
of as many parts as the pattern has, or it is `typeMismatch`. A tuple holds values
only, so a type in it is `noMatchingInit`.
:::

:::readable MojoGrimoire.Comptime.askedFunction?
*Rule: a function that a trait asks for.* With `comptime j: def(Int) thin -> Int` in the
trait `P`, code for any `X: P` may call `X.j(3)`, but `X.j` is no value there:
`unexpectedKeyword`, in a constant that nothing uses too. For a known type it is a
function like any other.
:::

:::readable MojoGrimoire.Comptime.isNoValue
*Definition: what is no value.* A type, a trait and a constant with parameters that
its use leaves open are names of compile time and not values. Printing one is
`notPrintable`.
:::

:::readable MojoGrimoire.Comptime.Scope.nestedHere
*Rule: the name of a nested function is taken.* After `def f()` in a block, `var f = e` in
the same block is `duplicate`. A block inside it may declare an `f` of its own.
:::

```pins
MojoGrimoire.Comptime.addFamily 11708784968363198357

MojoGrimoire.Comptime.localConstant 18332799113517725940

MojoGrimoire.Comptime.familyChecks 15571672169578981470

MojoGrimoire.Comptime.checkUnpacked 6120616008226480817

MojoGrimoire.Comptime.isNoValue 14164406853008304932

MojoGrimoire.Comptime.askedFunction? 15444581287088995604

MojoGrimoire.Comptime.Scope.nestedHere 15586998999495501489
```
