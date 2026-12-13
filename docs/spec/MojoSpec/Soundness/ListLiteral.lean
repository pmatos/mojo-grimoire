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
Suppose calls are safe at smaller fuel and the store agrees with the frame. Evaluating scalar expressions of a common type from left to right gives one operand per expression. Each operand has that type in the store the last expression leaves. The expressions may overwrite scalars in the variables' cells.
:::

:::readable MojoGrimoire.Soundness.readScalarLiteral
Reading the prepared operands of an integer or boolean list uses their values in the current store in element order. Each value narrows to the element type on entering the list. This read leaves the machine unchanged.
:::

:::readable MojoGrimoire.Soundness.evalListLiteral
With a matching frame and safe calls at smaller fuel, evaluating a literal of integers or booleans gives a list of the corresponding type. Its elements may overwrite scalars in the variables' cells.
:::

```pins
MojoGrimoire.Soundness.operandsScalar 12609497931368648437

MojoGrimoire.Soundness.readScalarLiteral 9522529246426094187

MojoGrimoire.Soundness.evalListLiteral 16804599988257303449
```
