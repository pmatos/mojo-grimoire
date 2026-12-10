import VersoManual
import MojoGrimoire.Check.Cycles
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Cycles`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Cycles of fields: readable blocks" =>

:::moduleDocs
:::

A struct cannot hold itself, directly or through arrays, since it would
have no finite layout. These definitions find the structs that the fields
of a struct lead to, and the cycles of fields that are rejected.

:::readable MojoGrimoire.Check.throughList
*Definition: list edges.* A field of type $`t` holds the struct it reaches
through a list when some list wraps it, under any number of arrays and
lists.
:::

:::readable MojoGrimoire.Check.successors MojoGrimoire.Check.reach
*Definition: reachable structs.* A field leads to the struct of its
element type. The successors of a struct, through the fields whose type
satisfies a predicate, are the structs that those fields lead to. The
structs reached from a set within $`n` steps are the set and, step by
step, the successors of the structs added by the last step that were not
reached yet, until a step adds none. When the $`n` steps run out before
that, the search gives nothing, rather than the structs it has reached so
far.
:::

:::readable MojoGrimoire.Check.rejectedCycle (pin := MojoGrimoire.Check.elemBase) (pin := MojoGrimoire.Check.throughList) (pin := MojoGrimoire.Check.successors) (pin := MojoGrimoire.Check.reach)
*Definition: rejected cycles.* A field leads to the struct of its element
type, through a list when some list wraps it. A cycle of fields none of
which is through a list is rejected: a struct that holds itself, directly
or through arrays, has no finite layout. A cycle with a field through a
list is accepted, whatever its other fields, since the list keeps it
finite, which Appendix A lists as a divergence. A
field of the struct $`S` that is not through a list is rejected when it
leads back to $`S` along fields none of which is through a list. Each
step of the search adds a struct of the program not reached yet, except
perhaps the last, which adds only names that the program does not
declare, so the search ends within one step more than the program has
structs. A search that runs out of steps rejects the field, so the check
never accepts a field it has not searched to the end.
:::

```pins
MojoGrimoire.Check.throughList 13152613785686072270

MojoGrimoire.Check.successors 3717434842932075819

MojoGrimoire.Check.reach 7734072837559769329

MojoGrimoire.Check.rejectedCycle 14246891239850781155

MojoGrimoire.Check.elemBase 16519205532748788881
```
