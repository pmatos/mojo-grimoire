import VersoManual
import MojoGrimoire.Parse.Decorators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Decorators`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The syntax of decorators: readable blocks" =>

:::moduleDocs
:::

The syntax of decorators, which stand before a function, a method, a struct, a
trait, a constant or a field.

:::readable MojoGrimoire.Parse.rootName MojoGrimoire.Parse.argNames MojoGrimoire.Parse.argInt MojoGrimoire.Parse.argEnds MojoGrimoire.Parse.decoratorArg MojoGrimoire.Parse.decoratorArgs MojoGrimoire.Parse.levelArgs MojoGrimoire.Parse.decorators
*Definition: decorators.*

$$`\begin{array}{lcl}
\mathit{decorator} & ::= & @x~(\,(\,(\mathit{arg}~(,~\mathit{arg})^*~,^?)^?\,)\,)^?~\mathsf{newline} \mid @e~\mathsf{newline} \\
\mathit{arg} & ::= & \mathit{string} \mid .x \mid \mathsf{InlineLevel}.x \mid k = (\mathit{string} \mid \mathsf{True} \mid \mathsf{False} \mid x) \mid e \mid k = e
\end{array}`

Each decorator is on a line of its own, and blank lines and comments may stand
between two. An expression $`e` that integers and integer constants make up counts as
its value, and any other by the names in it. In `@inline(e)` its value at
compile time is a level: `@inline(LEVEL)`, or `@inline(.never if DEBUG else .always)`.
:::

:::readable MojoGrimoire.Parse.expressionDecorated MojoGrimoire.Parse.refuseExpressions
*Rule: expressions as decorators.* Before a struct, an `enum`, a `union` or a trait, any
expression may follow the `@`, as in `@a.b` or `@"text"`, though none of them is a decorator with a meaning. A
function takes only a name, a dotted name with arguments, and a name with arguments: any
other expression is a syntax error on the line of the decorator.
:::

:::readable MojoGrimoire.Parse.takeDecorator MojoGrimoire.Parse.MethodDecorators MojoGrimoire.Parse.methodDecorators
*Definition: the decorators of a method.* `@staticmethod` and `@implicit` are
recorded with the struct. They stand among the other decorators of the method in
any order.
:::

:::readable MojoGrimoire.Parse.valueDecorators
*Rule: constants and fields.* A constant may have `@doc_hidden`, `@deprecated`,
`@stable` and `@unavailable`, whose rules are checked later (`constantDecorators`).
A field may have `@doc_hidden` alone. The error of
another decorator, `@staticmethod` and `@implicit` among them, is on the
decorator's own line.
:::

:::readable MojoGrimoire.Parse.checkFieldwise
*Rule: the argument of `@fieldwise_init`.* The decorator stands alone, or has
the one argument `"implicit"`. Any other form is a syntax error on its line,
and a syntax error inside the struct comes before it.
:::

```pins

MojoGrimoire.Parse.decoratorArg 3952791101389605637

MojoGrimoire.Parse.decoratorArgs 16026052137392105641

MojoGrimoire.Parse.decorators 1447799629147365759

MojoGrimoire.Parse.takeDecorator 13348595560306549417

MojoGrimoire.Parse.MethodDecorators 14825716978381100334

MojoGrimoire.Parse.methodDecorators 919357241283369365

MojoGrimoire.Parse.valueDecorators 9023379135337457668

MojoGrimoire.Parse.checkFieldwise 8830124463674157101

MojoGrimoire.Parse.argNames 16434040923839842499

MojoGrimoire.Parse.argInt 13857569303279939489

MojoGrimoire.Parse.argEnds 8318146617462139718

MojoGrimoire.Parse.levelArgs 9542688039245594088

MojoGrimoire.Parse.rootName 3501566774539769001

MojoGrimoire.Parse.expressionDecorated 4365509499528916420

MojoGrimoire.Parse.refuseExpressions 416732722285920703
```
