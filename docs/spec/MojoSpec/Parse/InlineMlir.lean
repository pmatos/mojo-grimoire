import VersoManual
import MojoGrimoire.Parse.InlineMlir
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The forms of inline MLIR: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Parse.withInlineMlir MojoGrimoire.Parse.ownMlirWords MojoGrimoire.Parse.wordsWithin MojoGrimoire.Parse.wordsOfType MojoGrimoire.Parse.withoutFunctions MojoGrimoire.Parse.startsFunction MojoGrimoire.Parse.firstDeclaration MojoGrimoire.Parse.declarationsOf
*Rule: names of the program come first.* `__mlir_type`, `__mlir_attr` and `__mlir_op` are no reserved
words. A program may give each to something else. A name that a file declares hides the word in the whole
file. One that a function declares, or that is a parameter of it, hides it in this function and in those
inside it. A parameter of a struct hides it in the struct, and a field or a method hides nothing.
:::

:::readable MojoGrimoire.Parse.declaresWord MojoGrimoire.Parse.onlyNames
*Rule: where a word is only a name.* After a `.`, before the `=` of an argument, and where it is declared, each
of these words is the name of a member, of a parameter or of what is declared: `x.__mlir_op` and
`f(__mlir_attr=3)` have nothing to do with MLIR.
:::

:::readable MojoGrimoire.Parse.mlirStep MojoGrimoire.Parse.MlirBracket MojoGrimoire.Parse.callStart MojoGrimoire.Parse.integerToks MojoGrimoire.Parse.mlirToks MojoGrimoire.Parse.startPart MojoGrimoire.Parse.endsPart MojoGrimoire.Parse.quotedText? MojoGrimoire.Parse.joinedTexts MojoGrimoire.Parse.scalarInt
*Rule: the forms.* A type is `__mlir_type.index`, with the name also between backticks, or as texts in
brackets. A constant is `` __mlir_attr.`3:index` ``, or texts and constants in brackets that are
joined. An operation is `` __mlir_op.`index.add` ``, then its attributes in brackets, if it has any, then its
operands in parentheses. ``__mlir_op[`index.add %{x}, %{y}`]`` is one written as a text. `Int(mlir_value=i)` gives the
number of an index. No other number type takes `mlir_value`, and neither does an `Optional` or a `Tuple`. Elsewhere it is a name like any other: a
function may have a parameter `mlir_value`.
:::

:::readable MojoGrimoire.Parse.namesInText MojoGrimoire.Parse.isPlainWord
*Definition: the names in a text.* Each name in the `%{…}` of an operation is read as a variable is. What is no name
there is an error.
:::

:::readable MojoGrimoire.Parse.otherIndexOperations MojoGrimoire.Parse.outsideOperation MojoGrimoire.Parse.otherValue
*Definition: what is outside the subset.* `cmp`, `bool.constant`, `casts` and `castu` have a result or an operand
that is no index, so they are outside the subset, and so is every operation of another dialect and every
truth value of MLIR.
:::

```pins
MojoGrimoire.Parse.withInlineMlir 11570289600643384670

MojoGrimoire.Parse.ownMlirWords 15904141672728614863

MojoGrimoire.Parse.declarationsOf 9330436629378891151

MojoGrimoire.Parse.mlirStep 18066586950537309597

MojoGrimoire.Parse.MlirBracket 1454740491400105385

MojoGrimoire.Parse.callStart 14550594875557540192

MojoGrimoire.Parse.integerToks 8622780343377015792

MojoGrimoire.Parse.mlirToks 6619906652731249183

MojoGrimoire.Parse.startPart 78638555418070584

MojoGrimoire.Parse.endsPart 11749223452823315659

MojoGrimoire.Parse.quotedText? 2091908979253838864

MojoGrimoire.Parse.joinedTexts 8718240723109124162

MojoGrimoire.Parse.scalarInt 14871745342275801879

MojoGrimoire.Parse.namesInText 2911381822188041635

MojoGrimoire.Parse.isPlainWord 4359056754778400839

MojoGrimoire.Parse.otherIndexOperations 8799949229592338642

MojoGrimoire.Parse.outsideOperation 11679047547491932803

MojoGrimoire.Parse.otherValue 13172500795945782631

MojoGrimoire.Parse.wordsWithin 15406757113514124135

MojoGrimoire.Parse.wordsOfType 16148791062741324427

MojoGrimoire.Parse.withoutFunctions 8760653366195090906

MojoGrimoire.Parse.startsFunction 2049028445884729095

MojoGrimoire.Parse.firstDeclaration 9931921875757638040

MojoGrimoire.Parse.declaresWord 1869133794984540402

MojoGrimoire.Parse.onlyNames 3415166605167578043
```
