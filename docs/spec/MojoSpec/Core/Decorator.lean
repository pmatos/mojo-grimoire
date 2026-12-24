import VersoManual
import MojoGrimoire.Core.Decorator
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Decorator`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Decorators: readable blocks" =>

:::moduleDocs
:::

A decorator stands on a line of its own before a declaration. One that says how
a declaration is compiled changes nothing in what a program does, but a wrong
one, or two that disagree, is an error.

:::readable MojoGrimoire.Core.DecoratorArg MojoGrimoire.Core.Decorator
*Definition: decorators.* A decorator has a name and, when it has parentheses, a
list of arguments. An argument is a string, an integer, a member of
`InlineLevel`, an expression whose value is one, or an argument given by name: a string, a truth value or a declaration.

```grammar MojoGrimoire.Core.DecoratorArg
a
text     \mathit{string}
number   n
level    .x
value    e
keyText  k=\mathit{string}
keyBool  k=b
keyName  k=x
```

```grammar MojoGrimoire.Core.Decorator
@
name  x
args  (a^*)^?
```
:::

:::readable MojoGrimoire.Core.alignmentOf
*Rule: alignment.* `@align(n)` asks for an alignment of $`n` bytes. The first
written counts when there are several.
:::

:::readable MojoGrimoire.Core.InlineLevel MojoGrimoire.Core.InlineLevel.ofName? MojoGrimoire.Core.Decorator.level? MojoGrimoire.Core.alwaysInlined
*Definition: inline levels.* A function is inlined into its callers as Mojo sees
fit, always, always and without a trace for a debugger, or never.

```grammar MojoGrimoire.Core.InlineLevel
\ell
automatic  \mathsf{automatic}
always     \mathsf{always}
nodebug    \mathsf{nodebug}
never      \mathsf{never}
```

`@inline(.x)` gives the level named $`x`. `@always_inline`, with or without empty
parentheses, gives $`\mathsf{always}`, `@always_inline("nodebug")` gives
$`\mathsf{nodebug}`, and `@no_inline` gives $`\mathsf{never}`. The first two
levels of these three have the function always inlined.
:::

```pins
MojoGrimoire.Core.alignmentOf 8782186048607843989

MojoGrimoire.Core.DecoratorArg 10203800039225214698

MojoGrimoire.Core.Decorator 2964152912783708244

MojoGrimoire.Core.InlineLevel 15266544119242487312

MojoGrimoire.Core.InlineLevel.ofName? 3902823052672410040

MojoGrimoire.Core.Decorator.level? 15608058942764390232

MojoGrimoire.Core.alwaysInlined 13056182600848558115
```
