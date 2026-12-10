import VersoManual
import MojoGrimoire.Check.RefPassing
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing a reference variable `mut`" =>

:::moduleDocs
:::

A variable `r` bound with `ref` to a variable `y` may be passed `mut` only when the reference may be changed through and, where ownership is validated, when `r` is still valid and `y` is initialized. It is passed as the location `y`, whole, so the rule of exclusivity compares it with the other locations of the call as `y`. A location passed `mut` clashes with no other location of a valid call: the locations of `two(x, r)`, with `r` bound to `x`, are rejected, as are any two locations that may both be `x` whole, one of them passed `mut`. A call records a change of each place passed `mut`, and a change of `r` is recorded on `y`; when every reference in scope points into whole variables, it invalidates none. These are facts about the parts of a call, each stated on its own.

:::readable MojoGrimoire.Check.RefFacts.checkArg_refMut
A valid argument `r` passed `mut`, where `r` is bound with `ref` to the variable `y`, needs a reference that may be changed through. It changes nothing, and is read again late as `r`. Where ownership is validated, `r` is valid and `y` is initialized.
:::

:::readable MojoGrimoire.Check.RefFacts.placeShape_var MojoGrimoire.Check.RefFacts.passedPlace_refVar MojoGrimoire.Check.RefFacts.passedPlace_plainVar
A variable has its own shape, whole. A variable bound with `ref` to the variable `y`, passed as a location, is passed as `y`, whole; it is lent mutably only to a `ref` parameter, and then when a subscript of it may change it. A variable that is no reference is passed as itself, whole.
:::

:::readable MojoGrimoire.Check.RefFacts.locationArgs_mutVar
A variable passed `mut` is passed as a location: the places it may be.
:::

:::readable MojoGrimoire.Check.RefFacts.checkExclusive_apart MojoGrimoire.Check.RefFacts.checkExclusive_same
In a valid call, a location passed `mut` clashes with no other location of the call. So two locations that may both be the variable `y` whole, the first passed `mut`, are rejected.
:::

:::readable MojoGrimoire.Check.RefFacts.checkExclusive_refVar_origin
A variable `r` bound with `ref` to the variable `y`, passed `mut`, may not be passed beside `y` itself, by any convention that passes `y` as a location: both are located at `y`, whole, as the locations of `r` and of `y` are.
:::

```pins
MojoGrimoire.Check.RefFacts.checkArg_refMut 16581438167147395538

MojoGrimoire.Check.RefFacts.placeShape_var 2623143108627319619

MojoGrimoire.Check.RefFacts.passedPlace_refVar 3463481569996031295

MojoGrimoire.Check.RefFacts.passedPlace_plainVar 14832339812490523780

MojoGrimoire.Check.RefFacts.locationArgs_mutVar 6182570073622119184

MojoGrimoire.Check.RefFacts.checkExclusive_apart 3558222203297713302

MojoGrimoire.Check.RefFacts.checkExclusive_same 4126330577991265237

MojoGrimoire.Check.RefFacts.checkExclusive_refVar_origin 8505447051246186027
```
