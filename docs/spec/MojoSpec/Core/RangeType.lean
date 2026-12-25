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

:::readable MojoGrimoire.Core.RangeType.baseName MojoGrimoire.Core.RangeType.name MojoGrimoire.Core.RangeType.ty MojoGrimoire.Core.rangeType? MojoGrimoire.Core.paramRange? MojoGrimoire.Core.rangeNames (pin := MojoGrimoire.Core.NumTy.key) (pin := MojoGrimoire.Core.NumTy.all)
*Type names.* The library types are named `_ZeroStartingRange`,
`_SequentialRange` and `_StridedRange`. These names in a diagnostic
omit the type parameter, the type of the elements, which still keeps
the types apart: a range of `Int8` cannot be assigned to a variable that
holds a range of `Int`. A program may declare its own struct with
the same spelling. Its instances have a distinct type.
:::

:::readable MojoGrimoire.Core.RangeType.supported MojoGrimoire.Core.RangeType.kind (pin := MojoGrimoire.Core.FloatFormat.width)
*The elements.* The three forms take the integers of any type. A range
of `Float64`, `Float32`, `Float16` or `BFloat16` needs an explicit step.
No other type has a range: not `Bool`, the boolean scalar, a
floating-point type of eight bits or a special format.
:::

:::readable MojoGrimoire.Core.RangeType.fields MojoGrimoire.Core.RangeType.decl
*Fields and ownership.* A range has the following fields. They have the
type of the elements, but `idx` is always an `Int`.

- `range(b)` has `curr` and `end`.
- `range(a, b)` has `start` and `end`.
- `range(a, b, s)` has `start`, `end`, `step` and `idx`.

A range is implicitly copyable and passed in registers. A transfer
of a range has the same effect as a copy. It conforms to `Iterator`, `Iterable`, `Sized` and `TrivialRegisterPassable`, and to the
traits of copies and moves. Reading or replacing a
range through an alias accesses the original place. Each field can
be written or passed by reference under the ordinary rules for fields.
For example, after `ref p = r.curr`, an assignment to `p` changes the
position of `r`.
:::

```pins
MojoGrimoire.Core.rangeNames 7961887072823933191

MojoGrimoire.Core.rangeArity 3743242795917788588

MojoGrimoire.Core.RangeForm 12828672632570302964

MojoGrimoire.Core.RangeType 16349973149902816359

MojoGrimoire.Core.RangeType.ofArity 17451277956751664409

MojoGrimoire.Core.RangeType.baseName 12849275219950935044

MojoGrimoire.Core.RangeType.name 6916377084030774613

MojoGrimoire.Core.RangeType.ty 11596111693978727736

MojoGrimoire.Core.rangeType? 16864213505513417325

MojoGrimoire.Core.RangeType.fields 16212798115197258864

MojoGrimoire.Core.RangeType.decl 2737425753295181176

MojoGrimoire.Core.NumTy.key 18290570475612689843

MojoGrimoire.Core.NumTy.all 18343886154167035538

MojoGrimoire.Core.RangeType.supported 14515910963556066542

MojoGrimoire.Core.RangeType.kind 17612950055320948839

MojoGrimoire.Core.FloatFormat.width 6619642652583461874

MojoGrimoire.Core.paramRange? 15789573181614926682
```
