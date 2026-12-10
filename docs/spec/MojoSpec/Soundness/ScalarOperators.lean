import VersoManual
import MojoGrimoire.Soundness.ScalarOperators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operator soundness" =>

:::moduleDocs
:::

Scalar operators preserve the types assigned by validation. The arithmetic
and comparison cases use execution's actual operations, including
wrapping integer arithmetic and the order on booleans. Short-circuiting
operators test the truth of their left operand themselves.

:::readable MojoGrimoire.Soundness.ScalarValue
An integer value inhabits the Mojo type `Int`, and so does an un-narrowed
integer literal expression. A boolean value inhabits `Bool`. An
uninitialized slot inhabits neither scalar type.
:::

:::readable MojoGrimoire.Soundness.ScalarValue.int_cases MojoGrimoire.Soundness.ScalarValue.narrow MojoGrimoire.Soundness.ValueOf.narrow
An integer scalar is either an `Int` or an integer literal expression.
Narrowing a scalar value keeps its type, and narrowing a value of a
scalar type keeps it a value of that type.
:::

:::readable MojoGrimoire.Soundness.ValueOf MojoGrimoire.Soundness.ScalarValue.valueOf MojoGrimoire.Soundness.ValueOf.scalar
*Definition: a value of a type.* A value of the type `None` is `None`, and a value of `Int` or `Bool` is a complete scalar of that type, so a value of a scalar type is a complete scalar.
:::

:::readable MojoGrimoire.Soundness.scalarUnary MojoGrimoire.Soundness.scalarBinary
When validation accepts a unary operator, an arithmetic operation or a
comparison on scalars, execution produces a value of the result type
and preserves the machine. The binary theorem concerns operations that
evaluate both operands. Short-circuiting tests the truth of its left operand itself.
:::

```pins
MojoGrimoire.Soundness.ScalarValue 3768074762401771101

MojoGrimoire.Soundness.ScalarValue.int_cases 7443762675838683487

MojoGrimoire.Soundness.ScalarValue.narrow 14487328744290474066

MojoGrimoire.Soundness.ValueOf.narrow 13316591919074928692

MojoGrimoire.Soundness.ValueOf 7960471687988370925

MojoGrimoire.Soundness.ScalarValue.valueOf 11095165839907865059

MojoGrimoire.Soundness.ValueOf.scalar 18030673276947912996

MojoGrimoire.Soundness.scalarUnary 12963336588406254958

MojoGrimoire.Soundness.scalarBinary 18128034179977374704
```
