import VersoManual
import MojoGrimoire.Parse.TermStart
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The start of an operand" =>

:::moduleDocs
:::

These definitions say which tokens can start an operand, and how far the first
token of one reaches: into a field of the name `List`, or into the string
literals beside it.

:::readable MojoGrimoire.Parse.nonOperandKeywords MojoGrimoire.Parse.startsOperand
*Definition: tokens that start an operand.* A token can start an
expression when it is a number or a string literal, one of the symbols
`+`, `-`, `~`, `*`, `(`, `[`, `{` and `==`, or a name that is not one of Mojo's
keywords `and`, `as`, `assert`, `break`, `case`, `class`,
`continue`, `del`, `elif`, `else`, `except`, `finally`, `for`, `from`,
`global`, `if`, `import`, `in`, `is`, `match`, `nonlocal`, `or`, `pass`,
`raise`, `return`, `struct`, `trait`, `try`, `while`, `with`, `yield`,
`__extension`, `__mlir_region`, `__match` and `__enum`. The end of a line, and the start or the end of a block, start no expression.
:::

:::readable MojoGrimoire.Parse.atListField
*Definition: a field of `List`.* After the prelude name `List`, a field is next when
`.` and a name $`a` follow, and either `List` has no attribute $`a`, or $`a`
is a member of `List` that `=` or an augmented assignment follows.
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

```pins
MojoGrimoire.Parse.nonOperandKeywords 13790039920514283859

MojoGrimoire.Parse.startsOperand 13913076104536322388

MojoGrimoire.Parse.atListField 15062524428773369965

MojoGrimoire.Parse.stringRest 18255458067004723072
```
