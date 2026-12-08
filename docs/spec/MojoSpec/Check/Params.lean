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

:::moduleDocs (fingerprint := "17933977108324489146")
:::

How a function holds each parameter when its body starts.

:::readable MojoGrimoire.Check.paramState (fingerprint := "17933977108324489146")
*Definition: parameters on entry.* A `read` parameter is read-only, a
`ref` parameter held as one, read-only too but subscripted as one that
may change, a `mut` parameter mutable, a `var` parameter owned, and the
`self` of `__deinit__` dying. A parameter of convention `out` is
constructing and holds no value: the `self` of `__init__`, and the `out`
parameter that is a function's result, which the body fills in the fresh
cell the call gives it. No parameter starts with a field moved out,
touched or built from its fields, and every other parameter holds its
whole value.
:::
