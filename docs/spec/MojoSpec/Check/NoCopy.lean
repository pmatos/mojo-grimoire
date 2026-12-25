import VersoManual
import MojoGrimoire.Check.NoCopy
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.NoCopy` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Copies of no value: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.noAttributes MojoGrimoire.Check.rejectNamedCopy MojoGrimoire.Check.rejectNoneCopy
*Rule: values without a `copy` method.* $`p.\mathsf{copy}()` with $`p` of type
$`\mathsf{None}`, of a function type or of the type of `"ab".value` is an unknown attribute: none
has attributes, `.copy()` included, and
Mojo says so as it types the call, before
it reads $`p`. The declared type follows from the path alone. When
that type is one of these, a type error in an index comes first,
but a read before initialization or a constant index out of bounds
comes later. Otherwise the ordinary subscript rules apply. Each index
is checked once in either case. A `copy` that a struct's name lacks
is rejected first, and so is `S.copy()` where $`S` names a type that has
`copy`: the call has no value to copy, so it lacks an argument
(`arityMismatch`).
:::

```pins
MojoGrimoire.Check.noAttributes 13119397231051116522

MojoGrimoire.Check.rejectNamedCopy 7220461481506756320

MojoGrimoire.Check.rejectNoneCopy 1716371442942948250
```
