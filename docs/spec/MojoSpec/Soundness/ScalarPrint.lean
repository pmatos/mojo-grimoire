import VersoManual
import MojoGrimoire.Soundness.ScalarPrint
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printing scalar arguments" =>

:::moduleDocs (fingerprint := "4849240949434827101")
:::

A print of scalar arguments either stops early, for lack of fuel or stack or at an index out of bounds, or succeeds, in the order of `print`: every argument is evaluated, from left to right, before any is read. It overwrites the store for the variables; an argument may call a function, which adds cells and may overwrite the scalars of variables passed `mut`.

:::readable MojoGrimoire.Soundness.PartLoads.overwrite MojoGrimoire.Soundness.partsScalar (fingerprint := "5403306080662515756")
An evaluated argument of `print` that loads still loads once the store is overwritten. Evaluating scalar arguments of `print`, from left to right, gives for each one an operand that loads in the store the last one leaves, and overwrites the store for the variables, since an argument may call a function.
:::

:::readable MojoGrimoire.Soundness.execScalarPrint (fingerprint := "9287700263569965962")
A print of scalar arguments, in the order of `print`, keeps the variables in scope and overwrites the store for them.
:::
