import VersoManual
import MojoGrimoire.Parse.InlineMlirText
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Texts of MLIR: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Parse.mlirBlanks MojoGrimoire.Parse.afterBlanks MojoGrimoire.Parse.goesOnMlirWord MojoGrimoire.Parse.mlirWord MojoGrimoire.Parse.isMlirInteger MojoGrimoire.Parse.mlirTypeWords MojoGrimoire.Parse.mlirOutsideWords MojoGrimoire.Parse.mlirDigits MojoGrimoire.Parse.startsOutside
*Definition: the words of a text.* Blanks and comments, from `//` to the end of the line, may stand between
two words. A word goes on with letters, digits, `_`, `$` and `.`, so `index32` is not `index`. The types
that a word names are `index`, those of integers such as `i32`, those of floating-point numbers, and `none`. A
text that starts with another type, or with `#`, `!`, `[`, `(`, `@`, `<` or a quote, is outside the subset.
:::

:::readable MojoGrimoire.Parse.MlirText MojoGrimoire.Parse.mlirConstant MojoGrimoire.Parse.mlirEntries MojoGrimoire.Parse.mlirAttribute
*Rule: a constant.* `3:index` is an index. The number is decimal, or in base 16 after `0x`, and may have a
minus sign before it. It must fit in 64 bits with a sign, and `-0` is an error. A number without a type
is no index. What follows a whole constant means nothing: `1_000:index` is the constant `1`, which is no index.
`{value = 3 : index}` holds constants by name.
:::

:::readable MojoGrimoire.Parse.mlirType
*Rule: a type.* Blanks and a comment may follow a type, and nothing else. No blank stands
before it.
:::

:::readable MojoGrimoire.Parse.MlirOperationText MojoGrimoire.Parse.mlirOperands MojoGrimoire.Parse.mlirTypeOf MojoGrimoire.Parse.mlirTypeList MojoGrimoire.Parse.generalOperation MojoGrimoire.Parse.mlirOperation
*Rule: an operation.* `index.add %{x}, %{y}` names an operation and its operands, each a name in `%{…}` without a
blank. `index.constant 3` holds its number. The general form is
`"index.add"(%{x}, %{y}) : (index, index) -> index`, where `%{type_of(x)}` may stand for a type.
:::

```pins
```
