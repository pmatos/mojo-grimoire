import VersoManual
import MojoGrimoire.Soundness.ScalarOperators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar operator soundness" =>

:::moduleDocs (fingerprint := "11549925358064554023")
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

:::readable MojoGrimoire.Soundness.scalarTruth MojoGrimoire.Soundness.scalarUnary MojoGrimoire.Soundness.scalarBinary (fingerprint := "7528708211028573079")
Testing a scalar for truth produces a boolean and preserves the machine.
When validation accepts a unary operator, an arithmetic operation or a
comparison on scalars, execution produces a value of the result type
and preserves the machine. The binary theorem concerns operations that
evaluate both operands. Short-circuiting uses the separate truth test.
:::
