import VersoManual
import MojoGrimoire.Check.StructResolution
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.StructResolution` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "Struct declarations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.synthesizesFieldwise MojoGrimoire.Check.passedInRegisters MojoGrimoire.Check.registerPassableStruct MojoGrimoire.Check.waitingStruct MojoGrimoire.Check.waitsFor MojoGrimoire.Check.fieldwiseCycle MojoGrimoire.Check.checkTyNames MojoGrimoire.Check.checkParamNames MojoGrimoire.Check.checkFieldTypes MojoGrimoire.Check.Resolution MojoGrimoire.Check.queueBound MojoGrimoire.Check.resolveStruct MojoGrimoire.Check.resolveRoot
*Rule: struct declarations.* A struct's declaration is resolved at its
place in the source, or earlier, when a struct resolved before it, or a
free function's signature before it, reaches it. Its conformances are
checked first (`checkConformances`): a name that is no trait of the
prelude is `unknownVariable`. Once its fields have distinct names and no
method has a field's name (`checkFieldNames`), a
`TrivialRegisterPassable` struct with a destructor breaks its trait,
`traitConformance` (`checkTrivialDestructor`). Then the rest of its
declaration is checked (`checkFieldDecls`): its destructor, then each of
its initializers in the order they are declared. Each initializer
parameter resolves the struct it reaches at this point, before any later
parameter or field type, and that struct waits for the one being
resolved. An ordinary method's parameters do not resolve struct
declarations here. Then each field's type, in order: it must be
declarable, and each struct it names, by value, as the elements of a
list or an array, or in a function type, has its conformances checked
there, which rejects that struct (`checkFieldTypes`). An unnamed parameter after a
named one in the field's type gives `invalidType` before any of its
names are resolved. The type is then taken from left to right:
each struct's conformances, a name that names no
type and a parameter name that repeats an earlier one of its function
type are rejected in the order they are written, each parameter's type
before its name (`checkTyNames`).
Then the fields, in two passes. First, a field that is a list or an
array of a struct, at any depth, leads to that struct. A struct that
declares no destructor, `__deinit__` or its older name `__del__`, gets
one synthesized, which needs each such field's struct. So does a
`@fieldwise_init` struct that synthesizes its initializer: one that
declares no initializer repeating it and is no `TrivialRegisterPassable`
struct with a field that is not register-passable
(`synthesizesFieldwise`). Any other struct that declares a destructor
goes on only through a field of lists or arrays of lists or arrays.

A struct waits for every struct that its fields reach when it synthesizes
a fieldwise initializer or is register-passable (`waitingStruct`), for
the struct that a field of nested lists or arrays reaches (`waitsFor`),
and always for a struct that its initializer parameter reaches. The
struct reached is then resolved at once, and waits for it and for every
struct that waits for it. A struct that does not wait for what its fields
reach is complete first: it goes on to those structs only after its own
checks below, together. A struct is *free* when nothing waits for it
and it is not resolved early for another struct, as the first of a group
taken below. A free struct resolves the structs its fields reach at once,
in field order, each as a free struct. Any other struct puts them at the
back of a queue, as one group. A group's structs that are resolved by the
time it is taken are skipped. A free struct that is no waiting struct
(`waitingStruct`) first, once its own checks are done and before its
fields' structs, takes each group queued so far: it resolves the group's
first struct early, and holds the rest of the group back. A free struct
ends by taking groups until the queue is empty: it resolves a group's
first struct free and puts the rest back at the end of the queue. Last,
it resolves the rests it held back, the last held first, each struct of
a rest in order and free.

Second, field by field. A synthesized fieldwise initializer needs each
field's type to move. A field that leads, not through a list, back to
its own struct, or to a struct that waits for it, cannot move, and
rejects the struct, `recursiveStruct` (`fieldwiseCycle`). A field of a
struct type that is not register-passable (`registerPassableStruct`)
resolves that struct now in a struct that synthesizes a fieldwise
initializer, and the struct reached waits for it. For example,
`@fieldwise_init struct Pair: var halves: Array[Pair, 2]` is rejected at
its declaration. So is `C` in the `@fieldwise_init` structs
`A: var b: Array[B, 2]`, `B: var c: List[C]` and
`C: var a: Array[A, 2]`, and `A` when
`struct S: def __init__(out self, x: List[A])` reaches the
`@fieldwise_init` struct `A: var s: Array[S, 2]`. Any other cycle of
arrays or by value is rejected after the struct's members, and any
other cycle through a list is accepted.

After the fields that it waits for resolve the structs they reach, an explicit
initializer that repeats the one a `@fieldwise_init` struct synthesizes
is `duplicate` (`repeatedFieldwise`). Such a struct synthesizes no
fieldwise initializer, so its fields are never rejected as a cycle, and
the repeat comes first. A `TrivialRegisterPassable` struct with a field that
is not register-passable (`trivialMisfit`) gets no synthesized
initializer and breaks its trait, `traitConformance`. Lastly, a struct whose values a trait makes copyable, explicitly or
implicitly, has the method `copy`, so a field named `copy` redefines it,
`duplicate` (`checkCopyField`); Mojo reports it here too, at the end of
the declaration, before the struct's other methods and every body.
:::

```pins
MojoGrimoire.Check.synthesizesFieldwise 195342779242256900

MojoGrimoire.Check.fieldwiseCycle 10960719537041645095

MojoGrimoire.Check.resolveStruct 11153870220471152638

MojoGrimoire.Check.waitsFor 2673181766679446518

MojoGrimoire.Check.registerPassableStruct 16039596985247028897

MojoGrimoire.Check.resolveRoot 12021497548089314624

MojoGrimoire.Check.passedInRegisters 11356006267537604992

MojoGrimoire.Check.waitingStruct 3418769956369248804

MojoGrimoire.Check.checkFieldTypes 7100305486179654875

MojoGrimoire.Check.queueBound 2107343105475545807

MojoGrimoire.Check.Resolution 7272034660759065592

MojoGrimoire.Check.checkTyNames 16380859681804141123

MojoGrimoire.Check.checkParamNames 13535014048046944775
```
