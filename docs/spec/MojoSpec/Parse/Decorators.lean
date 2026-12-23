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

:::readable MojoGrimoire.Parse.decoratorArg MojoGrimoire.Parse.decoratorArgs MojoGrimoire.Parse.outsideDecorators MojoGrimoire.Parse.decorators
*Definition: decorators.*

$$`\begin{array}{lcl}
\mathit{decorator} & ::= & @x~(\,(\,(\mathit{arg}~(,~\mathit{arg})^*~,^?)^?\,)\,)^?~\mathsf{newline} \\
\mathit{arg} & ::= & \mathit{string} \mid \mathsf{-}^?n \mid .x \mid \mathsf{InlineLevel}.x \mid k = (\mathit{string} \mid \mathsf{True} \mid \mathsf{False} \mid x)
\end{array}`

Each decorator is on a line of its own, and blank lines and comments may stand
between two. Four forms are outside the subset: `@always_inline("builtin")`,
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
`@deprecated` with a reason. A field may have `@doc_hidden` alone.
:::

```pins

MojoGrimoire.Parse.decoratorArg 4111192909708218605

MojoGrimoire.Parse.decoratorArgs 10555934297435664734

MojoGrimoire.Parse.outsideDecorators 13243760370168114256

MojoGrimoire.Parse.decorators 3561689214621769052

MojoGrimoire.Parse.takeDecorator 4600200474579561497

MojoGrimoire.Parse.MethodDecorators 238466206595499071

MojoGrimoire.Parse.methodDecorators 3985004509786611844

MojoGrimoire.Parse.valueDecorators 12400285646941629476
```
