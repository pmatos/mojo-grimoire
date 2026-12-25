import VersoManual
import MojoGrimoire.Parse.LengthValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conversions of a number of lanes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isLength MojoGrimoire.Parse.lengthFits MojoGrimoire.Parse.lengthInt MojoGrimoire.Parse.lengthAs?
*Rule: a number of lanes where a number is expected.* A `SIMDLength` converts
implicitly to every number type and to a vector, where it fills each lane:
`var x: Float32 = W`. It does not convert to a `Bool`. The other way round, only an
`Int` and an integer literal convert to a `SIMDLength`.
:::

:::readable MojoGrimoire.Parse.lengthOperands MojoGrimoire.Parse.lengthArgs
*Rule: a number of lanes as an operand.* When the left operand is a
`SIMDLength` and the right one an `Int` or an integer literal, the operation is that of
two `SIMDLength`s if they have the operator, and else that of two `Int`s: `W + 1` is a
`SIMDLength`, and `W % 2` an `Int`. In every other operation of a `SIMDLength` and a number it
takes the type of the number, so `1 + W` is an `Int` and `W + UInt8(1)` a `UInt8`.
A float literal is a `Float64` there.

The conversions written out take one too: `UInt8(W)`, `Bool(W)`.
:::

:::readable MojoGrimoire.Parse.lengthElements?
*Rule: a number of lanes in a list without a type.* The first element decides
between a `SIMDLength` and an integer literal: `[W, 3]` is a list of
`SIMDLength`, and `[3, W]` one of `Int`. Beside an `Int` that is no literal each
converts to the type of the other, so `[W, k]` is `typeMismatch`.
:::

```pins
MojoGrimoire.Parse.isLength 6237351766857431836

MojoGrimoire.Parse.lengthFits 18118863738200194009

MojoGrimoire.Parse.lengthInt 5140225358253831853

MojoGrimoire.Parse.lengthAs? 1433427354812066280

MojoGrimoire.Parse.lengthOperands 6571852917363839820

MojoGrimoire.Parse.lengthArgs 3342262560431268452

MojoGrimoire.Parse.lengthElements? 5328581051376749853
```
