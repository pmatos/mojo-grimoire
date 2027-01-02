import VersoManual
import MojoGrimoire.Comptime.Hidden
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a call passes for a closure: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.nextNumber MojoGrimoire.Comptime.innerNames
*Rule: the names in the body.* A function inside another sees the names of the
file and the constants and the types around it. Of the variables around it, a
closure sees those that it captures, and a plain function none: to use any other
one is `notCaptured`. So is a call of itself.
:::

:::readable MojoGrimoire.Comptime.envOf MojoGrimoire.Comptime.closuresOf
*Definition: what stands around a function.* The body of a function inside
another sees the names around it. Each `def` and each `lambda` makes a type of
its own, so the type of a value tells which closures it holds, and so what they
refer to.
:::

:::readable MojoGrimoire.Comptime.withHidden MojoGrimoire.Comptime.unusedMark MojoGrimoire.Comptime.hiddenRefs MojoGrimoire.Comptime.hiddenArgs MojoGrimoire.Comptime.methodPasses MojoGrimoire.Comptime.valueArgs
*Rule: a call passes the variables.* `f(a)` is a call with one more argument for
each variable that the closure `f` refers to: one that is read for `imm`, and a
`mut` one for `mut`. A function that is given a closure takes them too, to pass
them on. So the rules of the arguments of a call hold between these variables and
the arguments that are written: when `f` captures `x` by `mut`, `f(x)` is
`argumentExclusivity` where the parameter takes `x` by reference, and so is
passing two closures that both change `x`. The `deinit_with` of a type of the library, which hands each
value that it holds to the closure that it is given, takes the variables of that closure as well, and so does the
`binary_search_by` of a view. A pointer among these variables may lead to a place that only the caller can name, so the
function takes the origin of the pointer as a parameter too.
:::

:::readable MojoGrimoire.Comptime.keep MojoGrimoire.Comptime.rootOf MojoGrimoire.Comptime.usesAt
*Rule: a closure keeps variables alive.* Any use of a closure is a use of each
variable that it refers to, directly or through a closure that it captures. Such a
variable dies after the last statement that uses the closure. When several die
there, the `var` parameters of the function do first, the last one first, and
then the others, the last declared first.
:::

```pins
MojoGrimoire.Comptime.nextNumber 5329281158763101455

MojoGrimoire.Comptime.innerNames 8949165645728300569

MojoGrimoire.Comptime.envOf 14570376831938298918

MojoGrimoire.Comptime.closuresOf 8820476409400953031

MojoGrimoire.Comptime.withHidden 8334382081413510960

MojoGrimoire.Comptime.unusedMark 5616974042292876590

MojoGrimoire.Comptime.hiddenRefs 8192554778430397302

MojoGrimoire.Comptime.hiddenArgs 2376698776486335595

MojoGrimoire.Comptime.methodPasses 17557447829131789099

MojoGrimoire.Comptime.valueArgs 11813955119151315938

MojoGrimoire.Comptime.keep 1343308606905934496

MojoGrimoire.Comptime.rootOf 5169729037371194619

MojoGrimoire.Comptime.usesAt 1892238670245409063
```
