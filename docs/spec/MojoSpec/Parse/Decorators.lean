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

:::readable MojoGrimoire.Parse.decoratorArg MojoGrimoire.Parse.decoratorArgs MojoGrimoire.Parse.levelArgs MojoGrimoire.Parse.outsideDecorators MojoGrimoire.Parse.decorators
*Definition: decorators.*

$$`\begin{array}{lcl}
\mathit{decorator} & ::= & @x~(\,(\,(\mathit{arg}~(,~\mathit{arg})^*~,^?)^?\,)\,)^?~\mathsf{newline} \\
\mathit{arg} & ::= & \mathit{string} \mid \mathsf{-}^?n \mid .x \mid \mathsf{InlineLevel}.x \mid \mathit{expr} \mid k = (\mathit{string} \mid \mathsf{True} \mid \mathsf{False} \mid x)
\end{array}`

Each decorator is on a line of its own, and blank lines and comments may stand
between two. An expression stands only in `@inline(e)`, where its value at
compile time is a level: `@inline(LEVEL)`, or `@inline(.never if DEBUG else .always)`.
Four forms are outside the subset: `@always_inline("builtin")`,
which also limits what the function's body may do, `@explicit_destroy`,
`@unavailable` and `@stable`.
:::

:::readable MojoGrimoire.Parse.takeDecorator MojoGrimoire.Parse.MethodDecorators MojoGrimoire.Parse.methodDecorators
*Definition: the decorators of a method.* `@staticmethod` and `@implicit` are
recorded with the struct. They stand among the other decorators of the method in
any order.
:::

:::readable MojoGrimoire.Parse.valueDecorators
*Rule: constants and fields.* A constant may have `@doc_hidden`, and
`@deprecated` with a reason. A field may have `@doc_hidden` alone. The error of
another decorator, `@staticmethod` and `@implicit` among them, is on the
decorator's own line.
:::

:::readable MojoGrimoire.Parse.checkFieldwise
*Rule: the argument of `@fieldwise_init`.* The decorator stands alone, or has
the one argument `"implicit"`. Any other form is a syntax error on its line,
and a syntax error inside the struct comes before it.
:::

```pins
MojoGrimoire.Parse.levelArgs 11480398366041378768

MojoGrimoire.Parse.decoratorArg 4345292855594552999

MojoGrimoire.Parse.decoratorArgs 28262462946758720

MojoGrimoire.Parse.outsideDecorators 9890381243154268275

MojoGrimoire.Parse.decorators 15100032200035826998

MojoGrimoire.Parse.takeDecorator 13348595560306549417

MojoGrimoire.Parse.MethodDecorators 14825716978381100334

MojoGrimoire.Parse.methodDecorators 10952658583372850753

MojoGrimoire.Parse.valueDecorators 15941125953060469838

MojoGrimoire.Parse.checkFieldwise 8830124463674157101
```
