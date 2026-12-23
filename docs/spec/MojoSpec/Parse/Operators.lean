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

:::readable MojoGrimoire.Parse.isSimdName MojoGrimoire.Parse.dtypeArgument MojoGrimoire.Parse.lengthArgument MojoGrimoire.Parse.acceptParameter MojoGrimoire.Parse.simdArguments MojoGrimoire.Parse.simdTypeName (pin := MojoGrimoire.Core.NumTy.ofDType?)
*Definition: scalar and vector types by their `DType`.* `Scalar[DType.t]` and
`SIMD[DType.t, 1]` name the number type of the element type $`t`, and
`SIMD[DType.t, n]` the type of vectors with $`n` lanes. The parameters may be
named, `dtype` and `length`, and then stand in either order, and `DType` may be
left out before the dot. An element type that has no number type here is outside
the subset. Parameters that are not written out like this, such as a number of
lanes `n * 2`, are compile-time code: the type keeps their text until its
lanes are known.
:::

```pins
MojoGrimoire.Parse.compOps 10783235882272801618

MojoGrimoire.Parse.addOps 2834232228348425493

MojoGrimoire.Parse.mulOps 15721128989585286098

MojoGrimoire.Parse.OpLevel 14728404743327447493

MojoGrimoire.Parse.binaryLevels 2220298516056654354

MojoGrimoire.Parse.powOps 4692272205872146578

MojoGrimoire.Parse.acceptOp 38210782217467559

MojoGrimoire.Parse.augOps 17269632916365571990

MojoGrimoire.Parse.augCallee 5103374817292484562

MojoGrimoire.Parse.isSimdName 1694692389086477316

MojoGrimoire.Parse.simdArguments 3925421602749664111

MojoGrimoire.Parse.simdTypeName 10257424711791091100

MojoGrimoire.Core.NumTy.ofDType? 6891703875841203112

MojoGrimoire.Parse.floatLiteral 12756067411065991763

MojoGrimoire.Parse.acceptIs 11372085219221123604

MojoGrimoire.Parse.dtypeArgument 17766985102182681661

MojoGrimoire.Parse.lengthArgument 3055400183178211811

MojoGrimoire.Parse.acceptParameter 7635200485671039586
```
