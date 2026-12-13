import VersoManual
import MojoGrimoire.Check.ListRecheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Keeping a list element valid" =>

:::moduleDocs
:::

In `f(xs[1], shrink(xs))`, suppose `shrink` takes the list by `mut`. Locating `xs[1]` precedes the call to `shrink`, but reading it follows that call. The element could be gone by then. Such a call is invalid on a reachable path. Passing the whole list instead keeps a location for the list itself, which remains valid even when the list gets shorter.

:::readable MojoGrimoire.Check.checkExprAs_listRecheck
In a valid call with a resolved signature, each argument matches its parameter. In reachable flow, the recorded locations must still be readable once the last argument has been evaluated. This requirement applies before the effects of the outer call.
:::

:::readable MojoGrimoire.Check.invalidates_listElement MojoGrimoire.Check.requireUnchanged_listElement MojoGrimoire.Check.recheckLocs_listElement
A location carries a mark counting the changes recorded when the location was taken. In reachable flow, if the location is an element of a direct list variable, the changes since that mark cannot include a change of the whole list. This holds for each such location, wherever it occurs among the arguments.
:::

:::readable MojoGrimoire.Check.checkArg_place_mark
A place passed to a `read` or `mut` parameter carries the count reached after evaluating its indices.
:::

:::readable MojoGrimoire.Check.checkArgs_split MojoGrimoire.Check.checkArgs_listElement
The arguments and their parameters can be split at any matching position. The marks before and after the split, in order, give the marks of the whole call.

Suppose `xs[i]` is passed to a `read` or `mut` parameter and `xs` names the list directly. Earlier arguments may change `xs` before the element is located. In reachable flow, later arguments may change a different list or a single element of `xs`, but they may not change `xs` as a whole.
:::

```pins
MojoGrimoire.Check.checkExprAs_listRecheck 311392221658169384

MojoGrimoire.Check.invalidates_listElement 11393257096795933866

MojoGrimoire.Check.requireUnchanged_listElement 10792189959924864014

MojoGrimoire.Check.recheckLocs_listElement 15871646792905832467

MojoGrimoire.Check.checkArg_place_mark 16322104563077740265

MojoGrimoire.Check.checkArgs_split 355031227301523189

MojoGrimoire.Check.checkArgs_listElement 4233342519790976682
```
