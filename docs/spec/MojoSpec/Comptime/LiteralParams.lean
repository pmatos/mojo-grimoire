import VersoManual
import MojoGrimoire.Comptime.LiteralParams
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters that are literals: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.literalApplied MojoGrimoire.Comptime.literalSlot MojoGrimoire.Comptime.namesLiterals MojoGrimoire.Comptime.literalParam? MojoGrimoire.Comptime.literalsIn? MojoGrimoire.Comptime.ordinaryOf
*Definition: an open type of literals.* `IntLiteral`, `FloatLiteral` and
`StringLiteral` have one parameter, the literal. As the type of a parameter,
`a: IntLiteral`, they leave it open, and each call gives it. A program that declares a
type of such a name means its own.
:::

:::readable MojoGrimoire.Comptime.literalAs? MojoGrimoire.Comptime.literalGiven? MojoGrimoire.Comptime.anyLiteral
*Rule: what fits.* A literal fits, and so do an operation on literals and a
constant declared with no type: `f(3)`, `f(1 + 2)`. `3` fits a `FloatLiteral` too. Any other
value is `typeMismatch`, a variable that holds `3` among them.
:::

:::readable MojoGrimoire.Comptime.appliedLiteral? MojoGrimoire.Comptime.takenType MojoGrimoire.Comptime.literalNamed?
*Rule: the parameter is the literal.* In the body `a` is a name for the literal of
the call. After `f(300)`, `var x: Int8 = a` gives `44`, as `var x: Int8 = 300` does.
But `a` is a variable, so `comptime k = a` is `dynamicError`.
:::

```pins
```
