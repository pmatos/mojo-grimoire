import VersoManual
import MojoGrimoire.Soundness.ScalarPrint
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printing scalar arguments" =>

:::moduleDocs
:::

A print statement evaluates its arguments from left to right before reading any of them. A function called by an argument may add cells and overwrite variables passed `mut`. The statement can stop early for lack of fuel or stack space or at an index out of bounds.

:::readable MojoGrimoire.Soundness.PartLoads.overwrite MojoGrimoire.Soundness.partsScalar
An evaluated argument of `print` that loads still loads once the store is overwritten. A string literal gives its text directly and leaves the store unchanged. Scalar operands evaluate from left to right and can call functions. All of them still load in the store the last argument leaves.
:::

:::readable MojoGrimoire.Soundness.execScalarPrint
Printing scalar arguments interleaved with string literals keeps the variables in scope and overwrites the store for them.
:::

```pins
MojoGrimoire.Soundness.PartLoads.overwrite 11609352844543958243

MojoGrimoire.Soundness.partsScalar 5922643309153058039

MojoGrimoire.Soundness.execScalarPrint 12790321749042102726
```
