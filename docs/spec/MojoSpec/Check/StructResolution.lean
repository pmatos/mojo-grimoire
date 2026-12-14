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

:::readable MojoGrimoire.Check.synthesizesFieldwise MojoGrimoire.Check.pendingThrough MojoGrimoire.Check.fieldwiseCycle MojoGrimoire.Check.resolveStruct
*Rule: struct declarations.* A struct's declaration is resolved at its
place in the source, or earlier, when a struct resolved before it, or a
free function's signature before it, reaches it. Its conformances are
checked first (`checkConformances`): a name that is no trait of the
prelude is `unknownVariable`. Once its fields have distinct names and no
method has a field's name (`checkFieldNames`), a
`TrivialRegisterPassable` struct with a destructor breaks its trait,
`traitConformance` (`checkTrivialDestructor`). Then the rest of its
declaration is checked (`checkFieldDecls`): its destructor, each of its
initializers in the order they are declared, and then its field types.
Each initializer parameter resolves the struct it reaches at this point,
before any later parameter or field type. An ordinary method's parameters
do not resolve struct declarations here.
Then, field by field, a field that is a
list or an array of a struct, at any depth, resolves that struct now if
it is not resolved yet. A struct that declares no destructor,
`__deinit__` or its older name `__del__`, gets one synthesized, which
needs each such field's struct. So does a `@fieldwise_init` struct that
synthesizes its initializer: one that declares no initializer repeating
it and is no `TrivialRegisterPassable` struct with a field that is not
register-passable (`synthesizesFieldwise`). Any other struct that declares
a destructor goes on only through a field of lists or arrays of lists or
arrays. A field of a struct type leads nowhere.

The struct reached waits for the struct that reaches it when that struct
synthesizes a fieldwise initializer, is `TrivialRegisterPassable`, or the
field nests lists or arrays (`pendingThrough`). The synthesized
fieldwise initializer needs each field's type to move. A field that
leads, not through a list, back to its own struct, or to the struct that
reached it and waits for it, cannot move, and is rejected there,
`recursiveStruct` (`fieldwiseCycle`). For example,
`@fieldwise_init struct Pair: var halves: Array[Pair, 2]` is rejected at
its declaration, and so is `B` in
`@fieldwise_init struct A: var bs: List[B]` with
`@fieldwise_init struct B: var a: Array[A, 1]`. Any other cycle of
arrays is rejected after the struct's members, and a cycle through a list
is accepted. A field that leads back to a struct through an initializer
parameter alone is no cycle, and is accepted.

After these fields resolve the structs they reach, an explicit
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

MojoGrimoire.Check.pendingThrough 6316418439503607190

MojoGrimoire.Check.fieldwiseCycle 17307979265904300954

MojoGrimoire.Check.resolveStruct 14649363675143360417
```
