import VersoManual
import MojoGrimoire.Core.Conditional
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names for conditional expressions" =>

:::moduleDocs
:::

A conditional expression `a if c else b` has a *condition* `c` and two
*arms*, `a` and `b`. The names of this section are written so that no
program can spell them.

:::readable MojoGrimoire.Core.condCall
*Definition: the conditional as a call.* `a if c else b` is the call
`$if(c, a, b)` until the types of its arms are known. They decide whether
it is a reference to one of two places or a new value.
:::

:::readable MojoGrimoire.Core.assignCall MojoGrimoire.Core.typedRefCall
*Definition: two more forms as calls.* The assignment `x := e` inside an
expression is the call `$assign(x, e)`. The binding `ref x: T = e` is
`ref x = $typed(…, e)`, whose first argument holds the type $`T`.
:::

:::readable MojoGrimoire.Core.turnedLibrary
*Definition: arguments out of the order of the parameters.* A call `c` of the
standard library whose arguments stand in another order than its parameters is
`$turned(c, …)`, which also lists the place of each argument in the text.
:::

:::readable MojoGrimoire.Core.throughValueCall MojoGrimoire.Core.staticFound
*Definition: a static method called through a value.* `p.f(e)`, with $`f` static,
is the call `$static(p, S.f(e))` until what finds $`p` stands before the
statement. The place holds no operand of the call.
:::

:::readable MojoGrimoire.Core.condMark MojoGrimoire.Core.isCondValue
*Definition: the value of a conditional.* A conditional that makes a value
makes it in a hidden variable, and the statement that holds the conditional
takes the value from there. The value is no storage: no reference can name
it and no assignment can change it.
:::

:::readable MojoGrimoire.Core.turnMark MojoGrimoire.Core.elementMark
*Definition: an operand taken in its turn.* An argument that a call copies or
moves before it makes a later one goes to a hidden variable that stands for
the `var` parameter, so the call does not move it again. An element of a
literal that is read before a later one is made goes to a hidden variable of
its own.
:::

:::readable MojoGrimoire.Core.pickMark MojoGrimoire.Core.pickName MojoGrimoire.Core.pickArg?
*Definition: the choice between two places.* `$pick[T](c, a, b)` is a
reference to the place `a` of the type `T` when `c` holds, and to the place
`b` otherwise. The place cannot change through the reference that
`$view[T](c, a, b)` gives.
:::

:::readable MojoGrimoire.Core.fixedName MojoGrimoire.Core.fixedParam MojoGrimoire.Core.fixedArg?
*Definition: a reference that may not change its place.* `$fixed[T](p)` is a
reference to the place `p` of the type `T` through which it may not change,
even where `p` itself may.
:::

```pins

MojoGrimoire.Core.condCall 6830717675438779615

MojoGrimoire.Core.condMark 10684681537850627277

MojoGrimoire.Core.isCondValue 17382903076295383889

MojoGrimoire.Core.pickMark 9253144919660484877

MojoGrimoire.Core.pickName 17074771702971499539

MojoGrimoire.Core.pickArg? 13431244136693003797

MojoGrimoire.Core.assignCall 8490720091559001700

MojoGrimoire.Core.typedRefCall 12692061019375051547

MojoGrimoire.Core.fixedName 6292423961786412256

MojoGrimoire.Core.fixedParam 11028255852856109423

MojoGrimoire.Core.fixedArg? 2199096708677829483

MojoGrimoire.Core.turnMark 10442770055702840891

MojoGrimoire.Core.elementMark 3392550620427391530

MojoGrimoire.Core.turnedLibrary 11507309167135037221

MojoGrimoire.Core.throughValueCall 1797070700133623018

MojoGrimoire.Core.staticFound 10081275525095294392
```
