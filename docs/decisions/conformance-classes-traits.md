# Current decisions: conformance, structs that break a declared trait

This page continues [the error classes](conformance-classes.md) with the
class of a struct that breaks a rule of a trait it declares.

The human ruled on 2026-11-21 (#217): when a struct does not meet a trait
it declares, the model reports one class, `traitConformance`, and each
message of the pin for such a struct gets a pattern of
`diagnostics.json`, matched whole. The class lands with the first PR that
needs it; #194 and #230 share it.

`TrivialRegisterPassable` sets two rules on a declaration, which the pin
reports where it resolves the struct, as errors of its parse phase:

- every field's type is register-passable itself: "all members of
  'TrivialRegisterPassable' struct must themselves be
  'TrivialRegisterPassable'". `Int`, `Bool`, `None`, thin functions
  (`functions/register_passable_field`) and structs that declare the
  trait meet this requirement. Lists, arrays and structs that only
  move or copy fail it (`rejected/trivial_field_*`).
- it declares no destructor: "trivial types must not declare
  '__deinit__' methods; they are trivially destroyable", which names
  `__del__` for the older name (`rejected/trivial_deinit*`,
  `rejected/trivial_del*`).

Both patterns take each quoted name as `'.*'`, as every pattern of a
message that quotes a name does, so the second takes both spellings.
Where these errors come among the others of a declaration is in
[struct resolution](semantics-error-order-structs.md#resolving-a-structs-declaration).

Rejected: one class per message, and two classes, one for a missing
requirement and one for `TrivialRegisterPassable`'s rules (the human's
ruling).
