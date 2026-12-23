import VersoManual
import MojoGrimoire.Core.Way
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Way`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Ways out of a body: readable blocks" =>

:::moduleDocs
:::

A body ends normally, or it leaves by a `return`, a `break`, a `continue`
or an error. A cleanup runs on each of these ways, and what it destroys may
differ from one to the next. In

```
def f(k: Int) -> Int:
    var a = W(1)
    try:
        if k == 1:
            return 5
    finally:
        print("cleanup")
    use(a)
    return 6
```

the value of `a` dies before the cleanup when `f` returns 5, since no use of
it follows on that way. When the body ends normally, the call of `use` still
follows.

:::readable MojoGrimoire.Core.Way MojoGrimoire.Core.Way.all
*Definition: ways out.* The ways that leave a body before its normal end, in
a fixed order: a `return`, a `break`, a `continue`, the failure of a case, an
error, and an error of the `else` clause of a `try`, which goes `around` the
handler beside it. No cleanup has a copy for the last, since past that `try`
it is an error like any other.
:::

:::readable MojoGrimoire.Core.wayCopies MojoGrimoire.Core.wayCopy MojoGrimoire.Core.Way.name MojoGrimoire.Core.Way.head MojoGrimoire.Core.wayOf MojoGrimoire.Core.wayOf_head
*Definition: a cleanup for each way.* The explicit form of a cleanup is a
list of its copies, one for each way out of the body, with that of the
normal end last. Each copy destroys what dies on its way. The copies are
nested as the branches of an `if` whose conditions name the ways, and no
program as written has such a condition. A way with no copy takes that of
the normal end.
:::

:::readable MojoGrimoire.Core.filled
*Definition: what a statement stores.* A declaration with a value and an
assignment give a place a value, once the call that makes the value is done.
An error of that call leaves the place as it was.
:::

```pins
MojoGrimoire.Core.Way 12321009227786639929

MojoGrimoire.Core.Way.all 17867390076250451075

MojoGrimoire.Core.wayCopies 2825149622354901090

MojoGrimoire.Core.wayCopy 9373060248659521358

MojoGrimoire.Core.Way.name 9103098458195861921

MojoGrimoire.Core.Way.head 13673554781445275746

MojoGrimoire.Core.wayOf 15067435475473736694

MojoGrimoire.Core.wayOf_head 3835499544252696558

MojoGrimoire.Core.filled 10497709418272318283
```
