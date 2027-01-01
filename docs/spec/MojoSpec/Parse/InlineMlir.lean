import VersoManual
import MojoGrimoire.Parse.InlineMlir
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The forms of inline MLIR: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Parse.withInlineMlir MojoGrimoire.Parse.mlirBlock MojoGrimoire.Parse.mlirLine MojoGrimoire.Parse.wordsAround MojoGrimoire.Parse.wordsUnder MojoGrimoire.Parse.wordsAfter MojoGrimoire.Parse.wordsTyped MojoGrimoire.Parse.lineStarts MojoGrimoire.Parse.headWords MojoGrimoire.Parse.lineHead MojoGrimoire.Parse.lineHead.go MojoGrimoire.Parse.firstDeclaration MojoGrimoire.Parse.declarationsOf
*Rule: names of the program come first.* `__mlir_type`, `__mlir_attr` and `__mlir_op` are no reserved
words. A program may give each to something else, which hides the word in the block that declares the name and in
the blocks inside it. What stands on the line of a `for` or an `if`, after its `:`, is such a block. A name that a file declares does so in the whole file. A parameter hides the word in its function or
its struct, and the variable of a `for`, a `with` or an `except` in the lines under it: after these, the word has its own
meaning again. Each of several targets, as in `var a, __mlir_op = 3, 4`, is such a name. A field or a method hides nothing,
but a member of an extension does in the body of that extension.
:::

:::readable MojoGrimoire.Parse.declaresWord MojoGrimoire.Parse.onlyNames
*Rule: where a word is only a name.* After a `.`, before the `=` of an argument, and where it is declared, each
of these words is the name of a member, of a parameter or of what is declared: `x.__mlir_op` and
`f(__mlir_attr=3)` have nothing to do with MLIR.
:::

:::readable MojoGrimoire.Parse.mlirStep MojoGrimoire.Parse.MlirBracket MojoGrimoire.Parse.callStart MojoGrimoire.Parse.integerToks MojoGrimoire.Parse.mlirToks MojoGrimoire.Parse.startPart MojoGrimoire.Parse.endsPart MojoGrimoire.Parse.quotedText? MojoGrimoire.Parse.joinedTexts
*Rule: the forms.* A type is `__mlir_type.index`, with the name also between backticks, or as texts in
brackets. A constant is `` __mlir_attr.`3:index` ``, or texts and constants in brackets that are
joined. An operation is `` __mlir_op.`index.add` ``, then its attributes in brackets, if it has any, then its
operands in parentheses. ``__mlir_op[`index.add %{x}, %{y}`]`` is one written as a text.
:::

:::readable MojoGrimoire.Parse.namesInText MojoGrimoire.Parse.isPlainWord
*Definition: the names in a text.* Each name in the `%{…}` of an operation is read as a variable is. What is no name
there is an error.
:::

:::readable MojoGrimoire.Parse.otherIndexOperations MojoGrimoire.Parse.outsideOperation
*Definition: what is outside the subset.* `cmp`, `bool.constant`, `casts` and `castu` have a result or an operand
that is no index, so they are outside the subset, and so is every operation of another dialect.
:::

```pins
MojoGrimoire.Parse.mlirBlock 10099889079258624685

MojoGrimoire.Parse.mlirLine 8954963046919343717

MojoGrimoire.Parse.wordsAround 6268610173369572462

MojoGrimoire.Parse.wordsUnder 16173063127730989334

MojoGrimoire.Parse.wordsAfter 7478685067966973038

MojoGrimoire.Parse.wordsTyped 3717237798096301

MojoGrimoire.Parse.lineStarts 5890203475876579123

MojoGrimoire.Parse.headWords 8011122093817381460

MojoGrimoire.Parse.lineHead 1141966510268240465

MojoGrimoire.Parse.lineHead.go 5235624575775790930

MojoGrimoire.Parse.withInlineMlir 1922212508584736386

MojoGrimoire.Parse.declarationsOf 9330436629378891151

MojoGrimoire.Parse.mlirStep 5321396579197633566

MojoGrimoire.Parse.MlirBracket 12855635225447262621

MojoGrimoire.Parse.callStart 14550594875557540192

MojoGrimoire.Parse.integerToks 8622780343377015792

MojoGrimoire.Parse.mlirToks 6619906652731249183

MojoGrimoire.Parse.startPart 78638555418070584

MojoGrimoire.Parse.endsPart 11749223452823315659

MojoGrimoire.Parse.quotedText? 2091908979253838864

MojoGrimoire.Parse.joinedTexts 8718240723109124162

MojoGrimoire.Parse.namesInText 2911381822188041635

MojoGrimoire.Parse.isPlainWord 4359056754778400839

MojoGrimoire.Parse.otherIndexOperations 8799949229592338642

MojoGrimoire.Parse.outsideOperation 11679047547491932803

MojoGrimoire.Parse.firstDeclaration 9931921875757638040

MojoGrimoire.Parse.declaresWord 523799024965203972

MojoGrimoire.Parse.onlyNames 3415166605167578043
```
