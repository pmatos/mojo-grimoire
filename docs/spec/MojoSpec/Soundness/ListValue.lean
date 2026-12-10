import VersoManual
import MojoGrimoire.Soundness.ListValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values of list locals" =>

:::moduleDocs
:::

A local holds an `Int`, a `Bool`, or a list of either, each of its elements complete. Such a value leaves the blank `uninit` when it is taken out of its cell, and destroying it changes nothing: a list is destroyed by destroying its elements, and a scalar needs nothing.

:::readable MojoGrimoire.Soundness.LocalTy MojoGrimoire.Soundness.LocalValue MojoGrimoire.Soundness.LocalValue.narrow MojoGrimoire.Soundness.ScalarValues.narrowList MojoGrimoire.Soundness.Value.mem_narrowList
*Definition: the values of locals.* The type of a local is `Int`, `Bool`, or a list of either. A value of a local's type is a scalar of a scalar type, or a list each of whose elements is a scalar of the list's element type.
:::

:::readable MojoGrimoire.Soundness.LocalValue.toScalar MojoGrimoire.Soundness.LocalValue.ty MojoGrimoire.Soundness.LocalValue.scalarTy
A value of a local of a scalar type is a scalar. The type of a local's value is a local's type, and a value of a local's type that is also a scalar of some type has that type.
:::

:::readable MojoGrimoire.Soundness.LocalValue.blank
Taking a local's value out of its cell leaves `uninit`.
:::

:::readable MojoGrimoire.Soundness.destroyScalars MojoGrimoire.Soundness.destroyLocal
Destroying the scalars of a list one by one, and destroying a local's value, change nothing, and may exhaust the fuel or the depth.
:::

```pins
MojoGrimoire.Soundness.LocalTy 1067116858839283955

MojoGrimoire.Soundness.LocalValue 6326877542695946422

MojoGrimoire.Soundness.LocalValue.narrow 4492989372164580866

MojoGrimoire.Soundness.ScalarValues.narrowList 5994056420428922980

MojoGrimoire.Soundness.Value.mem_narrowList 4664588884548350724

MojoGrimoire.Soundness.LocalValue.toScalar 7167019977359923087

MojoGrimoire.Soundness.LocalValue.ty 4537053063951671491

MojoGrimoire.Soundness.LocalValue.scalarTy 6472444442088265689

MojoGrimoire.Soundness.LocalValue.blank 8052811973815663734

MojoGrimoire.Soundness.destroyScalars 12230639135738723350

MojoGrimoire.Soundness.destroyLocal 5010813409047203977
```
