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

:::readable MojoGrimoire.Core.DecoratorArg MojoGrimoire.Core.Decorator MojoGrimoire.Core.Decorator.knowing
*Definition: decorators.* A decorator has a name and, when it has parentheses, a
list of arguments. An argument is a string, an integer, a member of
`InlineLevel`, an expression in `@inline` whose value is one, or an argument given by
name: a string, a truth value or a declaration. Any other expression counts only for
the names in it, which must be declared where the decorator stands: a struct's own
parameters are known to its decorators.

```grammar MojoGrimoire.Core.DecoratorArg
a
text     \mathit{string}
number   n
level    .x
value    e
keyText  k=\mathit{string}
keyBool  k=b
keyName  k=x
other    e(x^*)
keyOther k=e
```

```grammar MojoGrimoire.Core.Decorator
@
name  x
args  (a^*)^?
```
:::

:::readable MojoGrimoire.Core.DecoratorArg.toExpr MojoGrimoire.Core.DecoratorArg.ofExpr? MojoGrimoire.Core.Decorator.toExpr MojoGrimoire.Core.Decorator.ofExpr?
*Definition: decorators in a block.* The abstract syntax writes the decorators of a
function inside another among the parts of its head, each under a mark that no program can
write, and reads them back from there.
:::

:::readable MojoGrimoire.Core.expressionDecorator MojoGrimoire.Core.calledDecorator
*Definition: other expressions.* A decorator that is another expression than a name with or
without arguments has a name that no program can write. Its arguments are the names in the
expression and, for `x.a`, the attribute.
:::

:::readable MojoGrimoire.Core.alignmentOf
*Rule: alignment.* `@align(n)` asks for an alignment of $`n` bytes. The first
written counts when there are several. The layout of a type
whose alignment is a parameter of its own, as in `@align(n)`, is outside the subset.
:::

:::readable MojoGrimoire.Core.InlineLevel MojoGrimoire.Core.InlineLevel.ofName? MojoGrimoire.Core.Decorator.level? MojoGrimoire.Core.alwaysInlined
*Definition: inline levels.* A function is inlined into its callers as Mojo sees
fit, always, always and without a trace for a debugger, always and by evaluating
it, or never.

```grammar MojoGrimoire.Core.InlineLevel
\ell
automatic  \mathsf{automatic}
always     \mathsf{always}
nodebug    \mathsf{nodebug}
builtin    \mathsf{builtin}
never      \mathsf{never}
```

`@inline(.x)` gives the level named $`x`. `@always_inline`, with or without empty
parentheses, gives $`\mathsf{always}`, `@always_inline("nodebug")` gives
$`\mathsf{nodebug}`, `@always_inline("builtin")` gives $`\mathsf{builtin}`, and
`@no_inline` gives $`\mathsf{never}`. The first two levels of these four have the
function always inlined, and the third has a rule of its own (`checkEvaluated`).
:::

:::readable MojoGrimoire.Core.unfitBody MojoGrimoire.Core.constantKeyStart MojoGrimoire.Core.constantKey
*Definition: marks among decorators.* A mark that no program can write stands among
the decorators of a function whose body, as written, does not fit them. A program
keeps the decorators of a constant under a key of its own, which has the name of the
constant and that of the struct around it.
:::

```pins
MojoGrimoire.Core.alignmentOf 12118272770434788908

MojoGrimoire.Core.DecoratorArg 6139164605767857752

MojoGrimoire.Core.Decorator 2964152912783708244

MojoGrimoire.Core.InlineLevel 1497040201897578153

MojoGrimoire.Core.InlineLevel.ofName? 3902823052672410040

MojoGrimoire.Core.Decorator.level? 5320477906584785157

MojoGrimoire.Core.alwaysInlined 13056182600848558115

MojoGrimoire.Core.Decorator.knowing 7740320820774535411

MojoGrimoire.Core.unfitBody 9719471743940690660

MojoGrimoire.Core.constantKey 16293498715010132811

MojoGrimoire.Core.constantKeyStart 927958894928925559

MojoGrimoire.Core.DecoratorArg.toExpr 6870427114265405295

MojoGrimoire.Core.DecoratorArg.ofExpr? 3873788913305794400

MojoGrimoire.Core.Decorator.toExpr 14176439458862152158

MojoGrimoire.Core.Decorator.ofExpr? 893037342509292910

MojoGrimoire.Core.expressionDecorator 3828061214646637863

MojoGrimoire.Core.calledDecorator 8234963347742993366
```
