import VersoManual
import MojoGrimoire.Comptime.SizedTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Comptime.SizedTypes` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Types with a number: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.sizedType?
*Rule: the number in a type.* The length of an `Array`, a `StaticTuple` or an `IndexList` and the size of a `BitSet` are constants
of the type `Int`. A number below zero makes a type as well. `IndexList[n, element_type=d]` names the type of its numbers, and is the
type `IndexList[n]` when $`d` is `DType.int64`.
:::

```pins
MojoGrimoire.Comptime.sizedType? 5031843780179773521
```
