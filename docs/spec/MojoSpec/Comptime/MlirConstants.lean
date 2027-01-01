import VersoManual
import MojoGrimoire.Comptime.MlirConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Indices while the program is built: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Comptime.pastedText MojoGrimoire.Comptime.joinedConstant
*Rule: constants joined in brackets.* ``__mlir_attr[`-`, k]`` joins texts and constants. A constant $`k` stands there as
the text `3 : index`, and what follows a whole constant means nothing. Nothing but blanks stands
before a parameter in brackets. A constant or a type of another kind than an index is `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.indexOfNumber MojoGrimoire.Comptime.mlirConstant? MojoGrimoire.Comptime.knownForm?
*Rule: indices that are known.* `n.__mlir_index__()` of a number that is known is an index that is known, and
`Int(mlir_value=i)` of such an index is a number that is known. Each may stand in brackets, in a constant and
in a type. An index is never converted: where another type is expected it is `typeMismatch`. The index of a
vector of several lanes is an error, but only where it is used.
:::

:::readable MojoGrimoire.Comptime.valueAttribute
*Rule: the attribute `value`.* `index.constant` takes an index that is a number where nothing is computed
(`reducedNumber?`). It must be one for all values of the parameters of the declaration, also in a function that nothing calls.
:::

:::readable MojoGrimoire.Comptime.knownNumber? MojoGrimoire.Comptime.plainPlace MojoGrimoire.Comptime.withKnownNumbers MojoGrimoire.Comptime.operatesOnIndices MojoGrimoire.Comptime.withKnownBrackets MojoGrimoire.Comptime.inlinedCall? MojoGrimoire.Comptime.inlinedMethod?
*Rule: a known call as the program runs.* A call of a function or of a static method with
`@always_inline("builtin")` that has operations on indices is replaced by its value in a function that runs, too, when its arguments are
known. An argument in brackets always is. One in parentheses is when it is made of numbers that are written, of constants with a name, whatever these
were made of, of such calls and of the operators that are no calls. So `half(m)` is known for a constant $`m`, and
`half(Int(-14) // 2)` is not. The value counts as a constant for the rest of the text only if an argument is an operation that is one.
:::

:::readable MojoGrimoire.Comptime.namedIndexValue? MojoGrimoire.Comptime.indexCall?
*Rule: `mlir_value`.* `Int(mlir_value=i)` gives the number of an index. `Int` takes it by any of its names, such as
`Scalar[DType.int]`, a constant that stands for the type, or one with parameters that gives it, `Same[Int]`.
Any other number type, `Bool`, an `Optional` and a `Tuple` have no such initializer: `noMatchingInit`. What the name means
decides, not how it is spelled: a struct or a function of the program named `Int8`, a variable, and a member such as
`x.Int` take `mlir_value` as they take any other name.
:::

:::readable MojoGrimoire.Comptime.indexMember? MojoGrimoire.Comptime.mlirStep
*Rule: an operation is no constant.* Where a constant must stand, in brackets, in a `comptime` or as a default, an
operation is `valueAsType`, whatever its operands are. A function that holds one may be called there.

A type parameter that stands for `__mlir_type.index` has the members that its bounds give it. The type as it is written has none.
The index of a vector that a name stands for is that of a constant.
:::

```pins
MojoGrimoire.Comptime.indexCall? 10741592642315889327

MojoGrimoire.Comptime.pastedText 14818305053175427831

MojoGrimoire.Comptime.joinedConstant 272507362232139941

MojoGrimoire.Comptime.indexOfNumber 105114523835228555

MojoGrimoire.Comptime.mlirConstant? 10662485415638380917

MojoGrimoire.Comptime.knownForm? 16942039931865026584

MojoGrimoire.Comptime.knownNumber? 5733821492845520812

MojoGrimoire.Comptime.plainPlace 6936443441088702802

MojoGrimoire.Comptime.withKnownNumbers 3272425842434200654

MojoGrimoire.Comptime.operatesOnIndices 11564973030870648354

MojoGrimoire.Comptime.withKnownBrackets 3378210035336921508

MojoGrimoire.Comptime.inlinedMethod? 14413992426948243690

MojoGrimoire.Comptime.namedIndexValue? 3332037824112426935

MojoGrimoire.Comptime.valueAttribute 18116051560208677813

MojoGrimoire.Comptime.inlinedCall? 11768108025161521708

MojoGrimoire.Comptime.indexMember? 2235770340513974881

MojoGrimoire.Comptime.mlirStep 4478214322495569676
```
