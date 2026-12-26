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

:::readable MojoGrimoire.Comptime.convertedLiteral?
*Rule: a variable of an open type of literals.* No value has the type of all literals,
so `var x: IntLiteral = 3` is `typeMismatch`, after the errors of the value itself, and
`var x: IntLiteral` alone is `invalidType`. Only a conversion gives the parameter:
`var x: FloatLiteral = 1` makes `x` the literal `1.0`.
:::

:::readable MojoGrimoire.Comptime.appliedLiteral? MojoGrimoire.Comptime.takenType MojoGrimoire.Comptime.literalNamed?
*Rule: the parameter is the literal.* In the body `a` is a name for the literal of
the call. After `f(300)`, `var x: Int8 = a` gives `44`, as `var x: Int8 = 300` does.
But `a` is a variable, so `comptime k = a` is `dynamicError`.
:::

```pins

MojoGrimoire.Comptime.literalApplied 17582323847480194519

MojoGrimoire.Comptime.literalSlot 10474621351366278127

MojoGrimoire.Comptime.namesLiterals 1515351461258591211

MojoGrimoire.Comptime.literalParam? 14876787587369555804

MojoGrimoire.Comptime.literalsIn? 17315658179900099293

MojoGrimoire.Comptime.ordinaryOf 6390169758838850369

MojoGrimoire.Comptime.literalAs? 2259077056155020941

MojoGrimoire.Comptime.literalGiven? 9667862600760354408

MojoGrimoire.Comptime.anyLiteral 5190259535165167177

MojoGrimoire.Comptime.appliedLiteral? 8071795134131052921

MojoGrimoire.Comptime.takenType 10316272288051970215

MojoGrimoire.Comptime.convertedLiteral? 5483671850422734195

MojoGrimoire.Comptime.literalNamed? 10822624844798467477
```
