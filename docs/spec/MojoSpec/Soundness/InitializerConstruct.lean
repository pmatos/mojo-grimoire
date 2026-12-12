import VersoManual
import MojoGrimoire.Soundness.InitializerConstruct
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Read-only fieldwise construction" =>

:::moduleDocs
:::

A fieldwise construction can supply the value for a field of a receiver that is still under construction.

:::readable MojoGrimoire.Soundness.initializerOperands
Suppose there is one argument per field. Each argument evaluates to an operand that reads as a whole value of the field's type. Both evaluation and reading leave the machine unchanged. Evaluating all arguments in order then gives one such operand per field, in order, and still leaves the machine unchanged.
:::

:::readable MojoGrimoire.Soundness.initializerConstruct
Suppose these conditions hold at every fuel and the struct has no explicit initializer. Reading the operands in order of rank places each value in its declared field after narrowing. Whenever the construction finishes, it gives a whole value of the struct type and leaves the machine unchanged.
:::

```pins
MojoGrimoire.Soundness.initializerOperands 2022264885611839364

MojoGrimoire.Soundness.initializerConstruct 5271914305284022129
```
