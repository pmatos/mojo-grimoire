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

:::readable MojoGrimoire.Check.synthesizesFieldwise MojoGrimoire.Check.waitingStruct MojoGrimoire.Check.PendingStruct MojoGrimoire.Check.fieldwiseCycle MojoGrimoire.Check.checkTyNames MojoGrimoire.Check.checkParamNames MojoGrimoire.Check.argumentStructs MojoGrimoire.Check.unknownOrigin? MojoGrimoire.Check.checkFieldTypes MojoGrimoire.Check.Resolution MojoGrimoire.Check.queueBound MojoGrimoire.Check.resolveStruct MojoGrimoire.Check.resolveRoot (pin := MojoGrimoire.Check.isIndexInvalid) (pin := MojoGrimoire.Check.indexInvalidType)
*Rule: struct declarations.* A struct's declaration is resolved at its
place in the source, or earlier, when a struct resolved before it, or a
free function's signature before it, reaches it. Its conformances are
checked first (`checkConformances`): a name that is no trait has the
error of its kind. Once its fields have distinct names and no
method has a field's name (`checkFieldNames`), a
`TrivialRegisterPassable` struct with a destructor breaks its trait,
`traitConformance` (`checkTrivialDestructor`). A field that the struct could
neither destroy nor move is `recursiveStruct` (`checkFieldEnds`,
`checkFieldMoves`). Then the rest of its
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
before its name (`checkTyNames`), a name by the error of its kind and
place (`nameError`). `Error` is a type like any other here. An origin in the type is one of
the struct's own parameters, written `Self.o`. Any other name is
`unknownVariable` (`unknownOrigin?`). One that does not fit a parameter `[o: MutOrigin]` is `typeMismatch`. An element of a tuple may have the type of `None`. A trait is no field's type: Mojo reports "struct
fields do not support trait types", `invalidType`. A type of the library around a type parameter whose bounds do not
give what it asks (`unprovenType?`), such as `Dict[Int, Self.T]` where a `Self.T` may not move, is a `typeMismatch`. A subscript in the field's type
can require a method. If an unnamed parameter follows a named one
in that method's signature, the lookup gives `invalidType` for the
offending type at this point. A field that wraps a struct in two
or more lists or arrays, in any combination, resolves that struct
as part of its type, before the next field's type, and so does one whose
type is a tuple, an `Optional` or a `Dict` with a struct among its arguments
(`argumentStructs`). For example, the
element struct of a field of type `List[Array[S, 2]]` is resolved
before the element struct of an earlier `Array[T, 2]` field.

A struct whose only field is of its own type, with `@fieldwise_init`, is
`duplicate`: its fieldwise initializer takes what the one that copies or moves
takes. Then the fields, in two passes. First, a single list or array of a
struct leads to that struct if it is still needed. A struct that
declares no destructor, `__deinit__` or its older name `__del__`, gets
one synthesized, which needs each such field's struct. So does a
`@fieldwise_init` struct that synthesizes its initializer: one that
declares no initializer repeating it (`synthesizesFieldwise`). A struct
declaring either register trait also needs each such field's struct,
even with a declared destructor. It checks each field against the trait
(`checkRegisterField`) after resolving that field's list or array element
and before going on to the next field. For a direct struct field only
the declared traits matter. A mismatch is `traitConformance`, before
any repeated fieldwise initializer. Any other struct with a declared
destructor goes on only through nested lists or arrays.

A struct waits for every struct that its fields reach when it synthesizes
a fieldwise initializer or is register-passable (`waitingStruct`), for
the struct that a field of nested lists or arrays reaches (`checkFieldTypes`),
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
field's type to move (`fieldwiseCycle`). Each waiting struct records
whether it waits through an initializer parameter or a field
(`PendingStruct`). An array that leads back to its own struct or a
waiting struct without passing through a list rejects its own struct,
`recursiveStruct`. A direct field of a non-register-passable struct
requires that struct's declaration. If it is waiting through an
initializer parameter, this would re-enter its initializer. The error
is then `recursiveStruct` at the initializer's owner. Waiting through a
field alone does not have this effect.

For example,
`@fieldwise_init struct Pair: var halves: Array[Pair, 2]` is rejected at
its declaration. So is `C` in the `@fieldwise_init` structs
`A: var b: Array[B, 2]`, `B: var c: List[C]` and
`C: var a: Array[A, 2]`, and `A` when
`struct S: def __init__(out self, x: List[A])` reaches the
`@fieldwise_init` struct `A: var s: Array[S, 2]`. With `var s: S` instead, the error is
at `S` if it is not register-passable. Any other cycle of
arrays or by value is rejected after the struct's members, and any
other cycle through a list is accepted.

After the fields that it waits for resolve the structs they reach, an explicit
initializer that repeats the one a `@fieldwise_init` struct synthesizes
is `duplicate` (`repeatedFieldwise`), but one of an extension may repeat it. Such a struct synthesizes no
fieldwise initializer, so its fields are never rejected as a cycle, and
the repeat comes first. Lastly, a struct whose values a trait makes copyable, explicitly or
implicitly, has the method `copy`, so a field named `copy` redefines it,
`duplicate` (`checkCopyField`), and then its decorators (`allDecorators`); Mojo reports it here too, at the end of
the declaration, before the struct's other methods and every body.
A pointer type that leaves its origin open is no type of a field, `invalidType`.
:::

```pins
MojoGrimoire.Check.synthesizesFieldwise 12592860181417405521

MojoGrimoire.Check.PendingStruct 6802589160569996315

MojoGrimoire.Check.fieldwiseCycle 6188943249819411972

MojoGrimoire.Check.resolveStruct 14129292509909025120

MojoGrimoire.Check.resolveRoot 15314193178183866241

MojoGrimoire.Check.waitingStruct 12513234226469487006

MojoGrimoire.Check.checkFieldTypes 16121365172261471069

MojoGrimoire.Check.queueBound 12401933414108398766

MojoGrimoire.Check.Resolution 7272034660759065592

MojoGrimoire.Check.checkTyNames 12572756172097029180

MojoGrimoire.Check.checkParamNames 1638585044704636649

MojoGrimoire.Check.isIndexInvalid 12347953731298580096

MojoGrimoire.Check.indexInvalidType 15802102634424194906

MojoGrimoire.Check.argumentStructs 12963817651481485673

MojoGrimoire.Check.unknownOrigin? 12358058043932859146
```
