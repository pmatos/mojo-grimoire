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

:::readable MojoGrimoire.Parse.compOps MojoGrimoire.Parse.addOps MojoGrimoire.Parse.mulOps MojoGrimoire.Parse.OpLevel MojoGrimoire.Parse.binaryLevels MojoGrimoire.Parse.powOps MojoGrimoire.Parse.acceptOp MojoGrimoire.Parse.acceptIs MojoGrimoire.Parse.acceptIn MojoGrimoire.Parse.comparisonOp
*Definition: operators.* The comparisons `<`, `<=`, `>`, `>=`, `==` and
`!=` take operands of the levels below them. From the loosest to the
tightest these are `|`; `^`; `&`; `<<` and `>>`; `+` and `-`; and `*`, `@`,
`//`, `%` and `/`. The operators of one level associate to the left. `**` binds
tighter still: it is tighter than a unary operator on its left and looser
than one on its right, and it associates to the right. So `-3 ** 2` is
$`-9`, `2 ** 3 ** 2` is $`512`, and `x ** -y` negates `y` alone.
`is`, `is not`, `in` and `not in` stand where a comparison does.
:::

:::readable MojoGrimoire.Parse.nonOperandKeywords MojoGrimoire.Parse.startsOperand
*Definition: tokens that start an operand.* A token can start an
expression when it is a number, a string literal or the start of a t-string, one of the symbols
`+`, `-`, `~`, `*`, `(`, `[`, `{` and `==`, or a name that is not one of Mojo's
keywords `and`, `as`, `assert`, `break`, `case`, `class`,
`continue`, `del`, `elif`, `else`, `except`, `finally`, `for`, `from`,
`global`, `if`, `import`, `in`, `is`, `match`, `nonlocal`, `or`, `pass`,
`raise`, `return`, `struct`, `trait`, `try`, `while`, `with`, `yield`,
`__extension`, `__mlir_region`, `__match` and `__enum`. The end of a line, and the start or the end of a block, start no expression.
:::

:::readable MojoGrimoire.Parse.augOps MojoGrimoire.Parse.augCallee
*Definition: augmented assignment.* Every binary operator but the
comparisons, `and` and `or` has an augmented assignment, written with a `=`
after it. `p += e` is read as a call of the callee `+=` with $`p` and $`e`,
which no name of a program is. Inference replaces it with a call of the
in-place method of $`p`'s struct, or with `p = p + e`, and likewise for the
other operators.
:::

:::readable MojoGrimoire.Parse.stringRest
*Definition: adjacent string literals.* In an expression, a run of string
literal tokens forms one string. Join their decoded text in order with
no separator. For example, `print("a" 'b')` prints `ab`, even with a
comment and a line break between the literals inside the parentheses. An
error after the run is on the line of its last literal.
A comma separates arguments, so `print("a", "b")` prints `a b`. A
docstring must be a single token.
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
MojoGrimoire.Parse.stringRest 18255458067004723072

MojoGrimoire.Parse.nonOperandKeywords 13790039920514283859

MojoGrimoire.Parse.startsOperand 7116464292282189471

MojoGrimoire.Parse.compOps 10783235882272801618

MojoGrimoire.Parse.addOps 2834232228348425493

MojoGrimoire.Parse.mulOps 10047635478245047656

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

MojoGrimoire.Parse.acceptIs 17350832077210084679

MojoGrimoire.Parse.dtypeArgument 17766985102182681661

MojoGrimoire.Parse.lengthArgument 3055400183178211811

MojoGrimoire.Parse.acceptParameter 7635200485671039586

MojoGrimoire.Parse.comparisonOp 7685702759104220011

MojoGrimoire.Parse.acceptIn 3345120166162909781
```
