import VersoManual
import MojoGrimoire.Parse.Operators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operators and scalar types" =>

:::moduleDocs
:::

The binary operators by their precedence, and the spelling of the types that
name one lane of a `SIMD` vector.

:::readable MojoGrimoire.Parse.compOps MojoGrimoire.Parse.addOps MojoGrimoire.Parse.mulOps MojoGrimoire.Parse.OpLevel MojoGrimoire.Parse.binaryLevels MojoGrimoire.Parse.powOps MojoGrimoire.Parse.acceptOp MojoGrimoire.Parse.acceptIs
*Definition: operators.* The comparisons `<`, `<=`, `>`, `>=`, `==` and
`!=` take operands of the levels below them. From the loosest to the
tightest these are `|`; `^`; `&`; `<<` and `>>`; `+` and `-`; and `*`, `//`,
`%` and `/`. The operators of one level associate to the left. `**` binds
tighter still: it is tighter than a unary operator on its left and looser
than one on its right, and it associates to the right. So `-3 ** 2` is
$`-9`, `2 ** 3 ** 2` is $`512`, and `x ** -y` negates `y` alone.
`is` and `is not` stand where a comparison does.
:::

:::readable MojoGrimoire.Parse.augOps MojoGrimoire.Parse.augCallee
*Definition: augmented assignment.* Every binary operator but the
comparisons, `and` and `or` has an augmented assignment, written with a `=`
after it. `p += e` is read as a call of the callee `+=` with $`p` and $`e`,
which no name of a program is. Inference replaces it with a call of the
in-place method of $`p`'s struct, or with `p = p + e`, and likewise for the
other operators.
:::

:::readable MojoGrimoire.Parse.floatLiteral
*Floating-point literals.* A decimal floating-point literal is an
expression that denotes its exact value.
:::

:::readable MojoGrimoire.Parse.isSimdName MojoGrimoire.Parse.dtypeArgument MojoGrimoire.Parse.lengthArgument MojoGrimoire.Parse.acceptParameter MojoGrimoire.Parse.simdArguments (pin := MojoGrimoire.Core.NumTy.ofDType?)
*Definition: scalar and vector types by their `DType`.* `Scalar[DType.t]` and
`SIMD[DType.t, 1]` name the number type of the element type $`t`, and
`SIMD[DType.t, n]` the type of vectors with $`n` lanes. The parameters may be
named, `dtype` and `length`, and then stand in either order, and `DType` may be
left out before the dot. An element type that has no number type here, a number
of lanes that is not written as one, and a parameter that is not a member of
`DType` are outside the subset.
:::

```pins
MojoGrimoire.Parse.compOps 1546868115845841154

MojoGrimoire.Parse.addOps 2473460508631056529

MojoGrimoire.Parse.mulOps 15669715484347288561

MojoGrimoire.Parse.OpLevel 17637295615511054925

MojoGrimoire.Parse.binaryLevels 5740250444058543272

MojoGrimoire.Parse.powOps 9686067315553277007

MojoGrimoire.Parse.acceptOp 9649063456534514178

MojoGrimoire.Parse.augOps 10506839826781507412

MojoGrimoire.Parse.augCallee 12094097229775910933

MojoGrimoire.Parse.isSimdName 14027077901595894499

MojoGrimoire.Parse.simdArguments 2923431170258816321

MojoGrimoire.Core.NumTy.ofDType? 1006962634569510163

MojoGrimoire.Parse.floatLiteral 4855821096396641160

MojoGrimoire.Parse.acceptIs 2493085734367138558
```
