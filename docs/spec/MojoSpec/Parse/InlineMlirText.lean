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
MojoGrimoire.Parse.mlirBlanks 7729470456536341851

MojoGrimoire.Parse.afterBlanks 6452237990771214635

MojoGrimoire.Parse.goesOnMlirWord 15902825933918278241

MojoGrimoire.Parse.mlirWord 2736469640811716167

MojoGrimoire.Parse.isMlirInteger 307165136118473179

MojoGrimoire.Parse.mlirTypeWords 17516826392328843690

MojoGrimoire.Parse.mlirOutsideWords 5662836562953095504

MojoGrimoire.Parse.mlirDigits 16421011665813086588

MojoGrimoire.Parse.startsOutside 12769098525548317147

MojoGrimoire.Parse.MlirText 17203276630655816882

MojoGrimoire.Parse.mlirConstant 6149696817089535743

MojoGrimoire.Parse.mlirEntries 18281904685582480634

MojoGrimoire.Parse.mlirAttribute 15029072655120720712

MojoGrimoire.Parse.mlirType 11676085153811039433

MojoGrimoire.Parse.MlirOperationText 7390260296971885704

MojoGrimoire.Parse.mlirOperands 3622448884475495559

MojoGrimoire.Parse.mlirTypeOf 12572246898007073279

MojoGrimoire.Parse.mlirTypeList 14365709336393217939

MojoGrimoire.Parse.generalOperation 9109373696857725637

MojoGrimoire.Parse.mlirOperation 17675787818025127192
```
