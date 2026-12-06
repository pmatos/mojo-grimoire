import VersoManual
import MojoGrimoire.Soundness.ScalarOperators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operator soundness" =>

:::moduleDocs (fingerprint := "10456632388429022717")
:::

Scalar operators preserve the types assigned by validation. The arithmetic
and comparison cases use execution's actual operations, including
wrapping integer arithmetic and the order on booleans. Short-circuiting
operators enter the evaluator separately and use the scalar truth-value lemma.

:::readable MojoGrimoire.Soundness.ScalarValue (fingerprint := "17352902732339008982")
An integer value inhabits the Mojo type `Int`. A boolean value inhabits
`Bool`. An uninitialized slot inhabits neither scalar type.
:::

:::readable MojoGrimoire.Soundness.ValueOf MojoGrimoire.Soundness.ScalarValue.valueOf MojoGrimoire.Soundness.ValueOf.scalar (fingerprint := "3282610446043723194")
*Definition: a value of a type.* A value of the type `None` is `None`, and a value of `Int` or `Bool` is a complete scalar of that type, so a value of a scalar type is a complete scalar.
:::

:::readable MojoGrimoire.Soundness.scalarUnary MojoGrimoire.Soundness.scalarBinary (fingerprint := "11724207803738457549")
When validation accepts a unary operator, an arithmetic operation or a
comparison on scalars, execution produces a value of the result type
and preserves the machine. The binary theorem concerns operations that
evaluate both operands. Short-circuiting tests the truth of its left operand itself.
:::
