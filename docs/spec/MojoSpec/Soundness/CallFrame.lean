import VersoManual
import MojoGrimoire.Soundness.CallFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls and the cells of the caller" =>

:::moduleDocs
:::

An ordinary function body starts with its parameters. It can change cells named by its parameters and cells it allocates. The permitted paths bound changes to struct cells. Ordinary calls here have no mutable struct arguments and leave every starting struct cell unchanged. Two parameters of different names may overlap only when both are `read` parameters.

:::readable MojoGrimoire.Soundness.Returns MojoGrimoire.Soundness.Returns.narrow MojoGrimoire.Soundness.StructBorrow MojoGrimoire.Soundness.ParamCellsAt MojoGrimoire.Soundness.ParamCells MojoGrimoire.Soundness.ParamCells.nil MojoGrimoire.Soundness.ParamCellsAt.plain MojoGrimoire.Soundness.ParamCellsAt.grow MojoGrimoire.Soundness.ParamCellsAt.cons
A result of type `None` is `None`. A result of a scalar type is a complete scalar of that type. Narrowing a result preserves its type.

The empty list of parameters needs no bindings. In general each parameter has one binding, in order, under its name. It names a part of a cell that holds a complete value of the parameter's type. A list or an owned argument occupies a root. A read-only struct parameter can borrow an entire struct or a whole struct field. When mutable field arguments are enabled, a mutable parameter may also borrow a whole struct or one of its complete parts, including a scalar field. A binding is owned exactly when the parameter is `var`. None of the bindings is a reference bound with `ref`. Any two with different names may overlap only if both are `read` parameters. Adding a parameter and its binding preserves these conditions when it meets the same requirements. Growing the store without changing its existing cells also preserves them.
:::

:::readable MojoGrimoire.Soundness.ParamValue MojoGrimoire.Soundness.LocalValue.param MojoGrimoire.Soundness.ParamValue.whole MojoGrimoire.Soundness.ParamValue.toScalar
A complete parameter value is a scalar, a whole struct, or a list of scalars. A list has the declared element type even when empty. Every complete local value can serve as a parameter value. Outside list types the whole value rule applies, and a scalar parameter always holds a scalar.
:::

:::readable MojoGrimoire.Soundness.Borrowed MojoGrimoire.Soundness.Borrowed.suffix
For each borrowed parameter the part of its cell named by its binding holds a complete value of its type. This excludes references bound with `ref`, whose referents may have no value yet. The same condition holds for every suffix of the environment.
:::

:::readable MojoGrimoire.Soundness.ConfinedTo.overwrites_bound
Suppose a confined run starts from an overwrite of the caller's store. Each permitted field write must be in a cell named by the caller. The same paths bound both the initial overwrite and the run. Each parameter is in a new cell, in a cell that held a struct, or at the root of a caller's scalar cell. In the last case the parameter borrows a scalar of its type. If none of these bindings is a reference bound with `ref` and each borrowed part holds a complete value of its type when the run finishes, the final store is also an overwrite of the caller's store.
:::

:::readable MojoGrimoire.Soundness.ParamsApart MojoGrimoire.Soundness.ParamsApart.consRead
Two parameters bound under different names may overlap only if both are `read` parameters. The same rule applies when adding another parameter.
:::

:::readable MojoGrimoire.Soundness.SafeInitializerBody
*Definition of a safe initializer body.* At each smaller fuel, the receiver starts in a separate cell with its root pending. The other parameters hold complete values. On successful exit from the body, including a return that supplies a value for the receiver, every part of the receiver is initialized. Apart from filling that cell, the body may allocate cells and change scalar parameters. Owned parameters can be cleared as they die. Borrowed parameters must still hold complete values.
:::

:::readable MojoGrimoire.Soundness.SafeCalls MojoGrimoire.Soundness.SafeCalls.mono
Call safety requires a valid program. It covers each ordinary function and each eligible explicit initializer of a declared struct. An ordinary function is safe to call below a fuel bound if the following holds for every smaller amount of fuel and every store and environment that bind its parameters. Its body may exhaust fuel or stack or stop at an index out of bounds. Otherwise it returns a value of its result type, remains confined to the parameters and leaves a complete value of the expected type in each borrowed part. An initializer must instead complete its separate receiver as described above. Both guarantees hold at every smaller fuel bound.
:::

```pins
MojoGrimoire.Soundness.ParamValue.toScalar 386858702629140955

MojoGrimoire.Soundness.ParamValue.whole 11530073699479913287

MojoGrimoire.Soundness.LocalValue.param 9545856129458227034

MojoGrimoire.Soundness.ParamValue 3619154359023304926

MojoGrimoire.Soundness.Returns 9741712121214912752

MojoGrimoire.Soundness.Returns.narrow 12282059734561650493

MojoGrimoire.Soundness.ParamCells 6701671879771848610

MojoGrimoire.Soundness.ParamCells.nil 15106910422034715965

MojoGrimoire.Soundness.ParamCellsAt.plain 14773368919259624605

MojoGrimoire.Soundness.ParamCellsAt.grow 3996418401028700826

MojoGrimoire.Soundness.ParamCellsAt.cons 6551027810462399145

MojoGrimoire.Soundness.Borrowed 10212240289427438595

MojoGrimoire.Soundness.Borrowed.suffix 13236460587253407524

MojoGrimoire.Soundness.ConfinedTo.overwrites_bound 18271351987595237559

MojoGrimoire.Soundness.ParamsApart 5402993357227528168

MojoGrimoire.Soundness.ParamsApart.consRead 16824646335157501203

MojoGrimoire.Soundness.SafeCalls 7573813322717862054

MojoGrimoire.Soundness.SafeCalls.mono 14773890815776842784

MojoGrimoire.Soundness.SafeInitializerBody 17682183777163728095

MojoGrimoire.Soundness.StructBorrow 16045422560138477268

MojoGrimoire.Soundness.ParamCellsAt 13618439223840459053
```
