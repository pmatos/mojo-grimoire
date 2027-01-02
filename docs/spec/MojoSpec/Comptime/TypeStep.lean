import VersoManual
import MojoGrimoire.Comptime.TypeStep
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a type means at compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.tyStep
*Definition: types at compile time.* A type may name constants and parameters: `List[T]`,
`Array[Int, 2 * n]`, `SIMD[DType.uint8, n]`, `Self.T`. A
type that leaves a parameter open is `invalidType`, but for the types of
arguments, of parameters and of variables with a first value. As the argument of
another type, or where a type parameter needs a type, it is a `typeMismatch`. A type of the
library with more arguments than it takes is an `arityMismatch` (`checkCount`). An
expression in the place of a type is what the section on types that an expression
picks says (`typeExpression`). The origins of a
struct are kept as written, beside the instance that its other arguments choose. A `Variant` of no
types is a `violatedConstraint`.
:::

:::readable MojoGrimoire.Comptime.plainOpen
*Rule: a claim on a type without brackets.* `def() thin -> Int where n > 0` speaks of the
parameters around it. Its values are those of `def() thin -> Int`, and it is a
`violatedConstraint` where the claim is false.
:::

```pins
MojoGrimoire.Comptime.tyStep 11255551667217698118

MojoGrimoire.Comptime.plainOpen 10748176988027928789
```
