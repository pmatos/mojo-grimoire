import VersoManual
import MojoGrimoire.Check.Params
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Params`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Parameters on entry: readable blocks" =>

:::moduleDocs
:::

How a function holds each parameter when its body starts.

:::readable MojoGrimoire.Check.paramState
*Definition: parameters on entry.* A `read` parameter is read-only, a
`ref` parameter held as one, read-only too but subscripted as one that
may change, a `mut` parameter mutable, a `var` parameter owned, and the
`self` of `__deinit__` dying. An `out` parameter is constructing.
By default it holds no value, so the body must fill its fresh cell.
The rules for `out self` in `bodyStates` account for the receiver's type
and fields. No parameter starts with a field moved out, touched or
built from its fields. Every convention other than `out` starts with
a whole value.
:::

```pins
MojoGrimoire.Check.paramState 17933977108324489146
```
