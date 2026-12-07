import VersoManual
import MojoGrimoire.Soundness.ListValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values of list locals" =>

:::moduleDocs (fingerprint := "6123297858299432266")
:::

A local holds an `Int`, a `Bool`, or a list of either, each of its elements complete. Such a value leaves the blank `uninit` when it is taken out of its cell, and destroying it changes nothing: a list is destroyed by destroying its elements, and a scalar needs nothing.

:::readable MojoGrimoire.Soundness.LocalTy MojoGrimoire.Soundness.LocalValue (fingerprint := "16974355756997794034")
*Definition: the values of locals.* The type of a local is `Int`, `Bool`, or a list of either. A value of a local's type is a scalar of a scalar type, or a list each of whose elements is a scalar of the list's element type.
:::

:::readable MojoGrimoire.Soundness.LocalValue.toScalar MojoGrimoire.Soundness.LocalValue.ty MojoGrimoire.Soundness.LocalValue.scalarTy (fingerprint := "11233045413219016781")
A value of a local of a scalar type is a scalar. The type of a local's value is a local's type, and a value of a local's type that is also a scalar of some type has that type.
:::

:::readable MojoGrimoire.Soundness.LocalValue.blank (fingerprint := "8052811973815663734")
Taking a local's value out of its cell leaves `uninit`.
:::

:::readable MojoGrimoire.Soundness.destroyScalars MojoGrimoire.Soundness.destroyLocal (fingerprint := "16001501144414348356")
Destroying the scalars of a list one by one, and destroying a local's value, change nothing, and may exhaust the fuel or the depth.
:::
