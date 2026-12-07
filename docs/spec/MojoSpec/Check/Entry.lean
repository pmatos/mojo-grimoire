import VersoManual
import MojoGrimoire.Check.Entry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Entry`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Parameters on entry" =>

:::moduleDocs (fingerprint := "8323209813676476079")
:::

:::readable MojoGrimoire.Check.paramState (fingerprint := "17933977108324489146")
*Definition: parameters on entry.* A `read` parameter is read-only, a
`ref` parameter held as one, read-only too but subscripted as one that
may change, a `mut` parameter mutable, a `var` parameter owned, the
`self` of `__init__` constructing and wholly uninitialized, and the
`self` of `__deinit__` dying. No parameter starts with a field moved out,
touched or built from its fields, and each holds its whole value but the
`self` of `__init__`, which holds nothing.
:::

:::readable MojoGrimoire.Check.outSelfState MojoGrimoire.Check.bodyStates MojoGrimoire.Check.bodyStates_of_no_out (fingerprint := "1645138064177464002")
*Definition: an `out` method's receiver.* A method other than
`__init__` that declares its `self` `out` has, in its body, a `self` of
type $`\mathsf{None}`: it starts constructing, holds nothing, and is never
built, since $`\mathsf{None}` has no field and no initializer. A body
starts from its parameters' states ($`\mathtt{paramState}`), with this
`self` the exception; where no parameter is `out`, those are the states
that $`\mathtt{paramState}` gives.
:::
