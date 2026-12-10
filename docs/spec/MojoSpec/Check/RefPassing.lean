import VersoManual
import MojoGrimoire.Check.RefPassing
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing a reference variable `mut`" =>

:::moduleDocs (fingerprint := "3735859344334972787")
:::

A variable `r` bound with `ref` to a variable `y` may be passed `mut` only when the reference may be changed through and, where ownership is validated, when `r` is still valid and `y` is initialized. It is passed as the location `y`, whole, so it is compared with the other locations of the call as `y`. A location passed `mut` clashes with no other location of a valid call: `two(x, r)`, with `r` bound to `x`, is rejected, as is any call that passes two locations that may both be `x`, one of them `mut`. The call records the change of `r` on `y`.

:::readable MojoGrimoire.Check.RefFacts.checkArg_refMut (fingerprint := "9501387036978967481")
A valid argument `r` passed `mut`, where `r` is bound with `ref` to the variable `y`, needs a reference that may be changed through. It changes nothing, and is read again late as `r`. Where ownership is validated, `r` is valid and `y` is initialized.
:::

:::readable MojoGrimoire.Check.RefFacts.placeShape_var MojoGrimoire.Check.RefFacts.passedPlace_refVar MojoGrimoire.Check.RefFacts.passedPlace_plainVar (fingerprint := "6146897839422164768")
A variable has its own shape, whole. A variable bound with `ref` to the variable `y`, passed as a location, is passed as `y`, whole; it is lent mutably only to a `ref` parameter, and then when a subscript of it may change it. A variable that is no reference is passed as itself, whole.
:::

:::readable MojoGrimoire.Check.RefFacts.locationArgs_mutVar (fingerprint := "6182570073622119184")
A variable passed `mut` is passed as a location: the places it may be.
:::

:::readable MojoGrimoire.Check.RefFacts.checkExclusive_apart MojoGrimoire.Check.RefFacts.checkExclusive_same (fingerprint := "4835157306719810705")
In a valid call, a location passed `mut` clashes with no other location of the call. So two locations that may both be the variable `y` whole, the first passed `mut` and not lent, are rejected.
:::

:::readable MojoGrimoire.Check.RefFacts.checkExclusive_refVar_origin (fingerprint := "10275996638256031971")
A variable `r` bound with `ref` to the variable `y`, passed `mut`, may not be passed beside `y` itself, by any convention that passes `y` as a location: both are located at `y`, whole.
:::
