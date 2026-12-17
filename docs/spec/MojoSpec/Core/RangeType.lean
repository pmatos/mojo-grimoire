import VersoManual
import MojoGrimoire.Core.RangeType
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Range types" =>

:::moduleDocs
:::

Each call of `range` gives a value. The number of arguments
distinguishes three types, even when two values give the same sequence.

:::readable MojoGrimoire.Core.RangeForm MojoGrimoire.Core.RangeType MojoGrimoire.Core.rangeArity MojoGrimoire.Core.RangeType.ofArity
*Choosing a form.* The one-argument form starts at zero. The
two-argument form takes both endpoints. The three-argument form
also takes a stride. A call of any other arity has no result.
The form and the scalar type of the elements
together determine the type of the result. For instance, assigning
`range(0, 3)` to a variable initialized with `range(3)` gives
`typeMismatch`. Both values contain the integers 0, 1 and 2.
:::

:::readable MojoGrimoire.Core.RangeType.baseName MojoGrimoire.Core.RangeType.name MojoGrimoire.Core.RangeType.ty MojoGrimoire.Core.rangeType? MojoGrimoire.Core.rangeNames
*Type names.* The library types are named `_ZeroStartingRange`,
`_SequentialRange` and `_StridedRange`. These names in a diagnostic
omit the type parameter. A program may declare its own struct with
the same spelling. Its instances have a distinct type.
:::

:::readable MojoGrimoire.Core.RangeType.fields MojoGrimoire.Core.RangeType.decl
*Fields and ownership.* An integer range has the following fields
of type `Int`.

- `range(b)` has `curr` and `end`.
- `range(a, b)` has `start` and `end`.
- `range(a, b, s)` has `start`, `end`, `step` and `idx`.

A range is implicitly copyable and passed in registers. A transfer
of a range has the same effect as a copy. Reading or replacing a
range through an alias accesses the original place. Each field can
be written or passed by reference under the ordinary rules for fields.
For example, after `ref p = r.curr`, an assignment to `p` changes the
position of `r`.
:::

```pins
MojoGrimoire.Core.rangeNames 2814423636294162597

MojoGrimoire.Core.rangeArity 6833633543913826082

MojoGrimoire.Core.RangeForm 12828672632570302964

MojoGrimoire.Core.RangeType 16349973149902816359

MojoGrimoire.Core.RangeType.ofArity 10996257933899033771

MojoGrimoire.Core.RangeType.baseName 18175364564109832340

MojoGrimoire.Core.RangeType.name 14864901660195950464

MojoGrimoire.Core.RangeType.ty 16345863162689985722

MojoGrimoire.Core.rangeType? 8688213918071326394

MojoGrimoire.Core.RangeType.fields 11731967754577768742

MojoGrimoire.Core.RangeType.decl 16097183239243448167
```
