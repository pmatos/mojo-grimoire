import VersoManual
import MojoGrimoire.Parse.Term
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a postfix form reads" =>

:::moduleDocs
:::

A field, an index, a transfer and a call may follow a term, one after the other.
Each reads what the forms before it have given.

:::readable MojoGrimoire.Parse.Term MojoGrimoire.Parse.Term.toExpr
*Definition: terms.* A postfix chain is a place when it reads fields
or indices of a name or of a call that returns a reference. A
place used where an expression is expected is read as a value.
:::

:::readable MojoGrimoire.Parse.Term.asPlace
*Definition: the place a postfix form reads.* A field, an index or a
transfer reads from a place. After a call or a quoted literal, it reads
from the location that the value names, and so does a field or a method
after an operator expression in parentheses. A pointer made by an operator or a
cast has one for `[]` and `[unsafe_offset=k]`. Any other value has none,
and the program is outside the subset.
:::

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

:::readable MojoGrimoire.Parse.appliedCallee
*Rule: brackets after a member.* The brackets in $`p.m[\mathit{args}](e^*)` hold
arguments of the method $`m` where the arguments read as such. When no call follows,
as in $`p.m[i, j]`, they hold the indices of an element of the field $`m`.
:::

```pins
MojoGrimoire.Parse.Term 12320195242334126305

MojoGrimoire.Parse.Term.toExpr 14255258425248099652

MojoGrimoire.Parse.nonOperandKeywords 13790039920514283859

MojoGrimoire.Parse.startsOperand 13913076104536322388

MojoGrimoire.Parse.stringRest 18255458067004723072

MojoGrimoire.Parse.Term.asPlace 277405735052815698

MojoGrimoire.Parse.atListField 15062524428773369965

MojoGrimoire.Parse.appliedCallee 3395105416270465912
```
