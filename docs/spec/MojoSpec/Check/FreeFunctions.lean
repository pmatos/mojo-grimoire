import VersoManual
import MojoGrimoire.Check.FreeFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Free functions in the type phase" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.funGroup MojoGrimoire.Check.groupFuns MojoGrimoire.Check.overloadsTogether MojoGrimoire.Check.typeOrder
*Rule: a name's declarations.* The type phase visits free functions by
the names written in the source. It visits all overloads of a name in
their order at the first declaration of that name. Each struct keeps
its place among the first declarations. For example, with `f()`, then
`struct S`, `g()` and `f(i: Int)`, the signature and body of `f()`
come first, then the signature and body of `f(i: Int)`, then the
declaration of `S`, and then `g()`. Flow still visits the bodies in
source order.
:::

:::readable MojoGrimoire.Check.turnOrder
*Definition: the order of turns.* A declaration that no use needs earlier has
its turn at its place in the text, with the overloads of its name. A struct
may have members that only its traits supply; they have no place in the text
and change nothing for the others.
:::

:::readable MojoGrimoire.Check.typeOrder_perm
*Theorem: every declaration is visited.* Grouping preserves every
declaration and the number of times it occurs, also when the program
uses the default declaration order.
:::

:::readable MojoGrimoire.Check.declFun MojoGrimoire.Check.storedOrder MojoGrimoire.Check.matchingFuns MojoGrimoire.Check.namedFuns
*Definition: the declarations a call looks up.* Each free function
occupies one place in the declaration order. When that order lists
functions as stored, both give the same sequence of matches. A call of
an overloaded name looks up all its overloads in declaration order,
even when none fits or several fit equally well. A call of any other
free function looks up its first declaration.
:::

```pins
MojoGrimoire.Check.funGroup 6413838543321243025

MojoGrimoire.Check.groupFuns 1782900219969960985

MojoGrimoire.Check.typeOrder 2874795987014019865

MojoGrimoire.Check.typeOrder_perm 11616017274113464017

MojoGrimoire.Check.declFun 3212195480692558160

MojoGrimoire.Check.storedOrder 2882200781318839204

MojoGrimoire.Check.matchingFuns 9797556852439575535

MojoGrimoire.Check.namedFuns 8333665947778464732

MojoGrimoire.Check.overloadsTogether 259691013281863546

MojoGrimoire.Check.turnOrder 6981690749605540971
```
