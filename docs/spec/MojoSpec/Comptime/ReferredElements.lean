import VersoManual
import MojoGrimoire.Comptime.ReferredElements
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Where the elements of an iterable end: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.packedArgs MojoGrimoire.Comptime.Uses MojoGrimoire.Comptime.Ending MojoGrimoire.Comptime.Uses.inExpr MojoGrimoire.Comptime.Uses.unseen MojoGrimoire.Comptime.Uses.before
*Definition: a last use that the claim reaches.* It is a use of the value by its own name. A use by a
reference to it (`ref y = x`) is none, nor is one as an argument among any number of arguments of any types,
as those of `print`, `String`, `format`, a t-string and `def f[*Ts: AnyType](*xs: *Ts)`. Nor is
a use in only one part of `a if c else b`, or in only the second operand of `and` and `or`.
:::

:::readable MojoGrimoire.Comptime.Uses.stmt MojoGrimoire.Comptime.Uses.block
*Definition: a value that is lost.* The walk goes from the end of the body to its start and
knows of each statement whether the value is used after it. A value is lost where its last use
is not one that the claim reaches, and where a branch or a loop goes on in two ways, of which only one uses the value.
`break`, `continue`, `return` and a caught error go on where they lead.
:::

:::readable MojoGrimoire.Comptime.noteLost MojoGrimoire.Comptime.refuseElement MojoGrimoire.Comptime.refuseMade
*Rule: the elements of an `Iterable`.* With `X: Iterable` and `xs: X`, a `where` that says that
`X.IteratorType[origin_of(xs)].Element` is `Deinitable` lets the loop destroy its elements, but
not where one is lost. That is `missingExplicitDestruction`:
```
def f[X: Iterable](xs: X, c: Bool) where conforms_to(
    X.IteratorType[origin_of(xs)].Element, Deinitable
):
    for x in xs:
        if c:
            g(x)  # when c is False, nothing ends x
```
It is valid with another `g(x)` after the `if`, or with `for var x in xs`. `for ref x in xs` never is. An
element that no variable holds follows the same rule: `g(next(it))` is valid, `print(next(it))`
and `ref y = next(it)` are not.
:::

```pins

MojoGrimoire.Comptime.packedArgs 14078871324712687175

MojoGrimoire.Comptime.Uses 16997456186281763234

MojoGrimoire.Comptime.Ending 8041186980652938017

MojoGrimoire.Comptime.Uses.inExpr 8065409743425022907

MojoGrimoire.Comptime.Uses.unseen 9366237870544923791

MojoGrimoire.Comptime.Uses.before 18158444134743891444

MojoGrimoire.Comptime.Uses.stmt 5206356861220938855

MojoGrimoire.Comptime.Uses.block 1518132947194508159

MojoGrimoire.Comptime.noteLost 15985911023064475715

MojoGrimoire.Comptime.refuseElement 11741860999123222448

MojoGrimoire.Comptime.refuseMade 1185801952025270923
```
