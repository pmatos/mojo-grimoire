import VersoManual
import MojoGrimoire.Soundness.ListLiteral
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List literals" =>

:::moduleDocs
:::

A list literal of scalar elements, `[e₁, …, eₙ]` of the type `List[u]`, or `List[u]()` when it has none, evaluates its elements left to right, each from the machine the one before it leaves, then reads them, and gives the list of the values read. An element may call a function, which may overwrite the scalars of variables passed `mut`, so an element located before the call is read with the value the call leaves.

:::readable MojoGrimoire.Soundness.operandsScalar
When every function is safe to call below the fuel and the store agrees with the frame of the variables, evaluating scalar expressions of a type, left to right, gives for each an operand of the type in the store the last one leaves, and overwrites the store for the variables.
:::

:::readable MojoGrimoire.Soundness.evalListLiteral
Under the same conditions, a list literal of scalar elements of the type `u`, an `Int` or a `Bool`, gives a list of scalars of the type `u`, and overwrites the store for the variables.
:::

```pins
MojoGrimoire.Soundness.operandsScalar 13126450326262753185

MojoGrimoire.Soundness.evalListLiteral 5982605397430630484
```
