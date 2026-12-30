import VersoManual
import MojoGrimoire.Parse.InlineMlir
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The forms of inline MLIR: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Parse.withInlineMlir MojoGrimoire.Parse.ownMlirWords MojoGrimoire.Parse.declarationsOf
*Rule: names of the program come first.* `__mlir_type`, `__mlir_attr` and `__mlir_op` are no reserved
words. A program may give each to something else. A name that a file declares hides the word in the whole
file, and one that a function declares hides it in this function.
:::

:::readable MojoGrimoire.Parse.mlirStep MojoGrimoire.Parse.MlirBracket MojoGrimoire.Parse.callStart MojoGrimoire.Parse.integerToks MojoGrimoire.Parse.mlirToks MojoGrimoire.Parse.startPart MojoGrimoire.Parse.endsPart MojoGrimoire.Parse.quotedText? MojoGrimoire.Parse.joinedTexts MojoGrimoire.Parse.scalarInt
*Rule: the forms.* A type is `__mlir_type.index`, with the name also between backticks, or as texts in
brackets. A constant is `` __mlir_attr.`3:index` ``, or texts and constants in brackets that are
joined. An operation is `` __mlir_op.`index.add` ``, then its attributes in brackets, if it has any, then its
operands in parentheses. ``__mlir_op[`index.add %{x}, %{y}`]`` is one written as a text. `Int(mlir_value=i)` gives the
number of an index. No other number type takes `mlir_value`.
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
```
