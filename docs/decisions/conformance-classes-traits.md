# Current decisions: conformance, structs that break a declared trait

This page continues [the error classes](conformance-classes.md) with the
class of a struct that breaks a rule of a trait it declares.

The human ruled on 2026-11-21 (#217): when a struct does not meet a trait
it declares, the model reports one class, `traitConformance`, and each
message of the pin for such a struct gets a pattern of
`diagnostics.json`, matched whole. The class also covers #194 and #230.

The human ruled on 2026-11-21 (#194) that the following two errors
share that class. Each pattern is anchored and accepts the name slots
in the message, including the field and its type inside backticks.

- "'C' does not implement all requirements for 'Comparable'" reports a
  missing requirement. It can occur even for an unused type.
- “function instantiation failed” with the note “constraint failed:
  Could not derive Equatable for P - member field `q: Q` does not
  implement Equatable” reports the field that prevents derivation. The
  message and note must match together. An unused default is allowed.

The human ruled on 2026-12-12 (#1178) that “function instantiation failed”
with the note “constraint failed: List iteration requires the element to
be `Copyable`.” is `violatedConstraint`. The pattern requires that whole
message and note, including the period. The element implements its
declared traits, but the operation needs an additional constraint.
The rejected alternative was a class specific to this iteration error.

A list of traits may give each a condition, `K where c` (#1945). A list
whose conditions do not agree, as when a trait's condition does not imply
that of its parent, breaks a rule of a declared trait too, so its three
messages have the class `traitConformance`
([the rule](../../tests/sweep/conditional-conformance/README.md#rule)).

A list may also opt out of a trait, `not K` (#2051). A list that names a
trait and opts out of it or of a parent it needs, that opts out of one
twice, or that writes `not` where it has no meaning, breaks the same rule,
so its eight messages are `traitConformance`. So is "cannot synthesize move
constructor because field 'F' has non-movable and non-implicitly-copyable
type 'T'": the struct conforms to `Movable`, by default, and cannot. A name
in `not K` that is no trait keeps the class of any unknown name. The errors
of `@explicit_destroy`, a decorator with a wrong argument or on a struct
that is `Deinitable`, are `invalidDecorator`
([the rule](../../tests/sweep/explicit-destruction/README.md#rule)).

A struct that declares a copy or move initializer of its own beside
`TrivialRegisterPassable`, or a move initializer beside `RegisterPassable`,
is a `traitConformance` too (#2051).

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

`RegisterPassable` also requires each field to meet its own trait.
It accepts the same types and additionally a struct declaring just
`RegisterPassable`. It allows a destructor. The same anchored member
pattern already matches "all members of 'RegisterPassable' struct must
themselves be 'RegisterPassable'" (#1402, `rejected/type_1402_*`).

Both patterns take each quoted name as `'.*'`, as every pattern of a
message that quotes a name does, so the second takes both spellings.
Where these errors come among the others of a declaration is in
[struct resolution](semantics-error-order-structs.md#resolving-a-structs-declaration).

Rejected: one class per message, and two classes, one for a missing
requirement and one for `TrivialRegisterPassable`'s rules (the human's
ruling).

Two traits that each give a default for one method, or for one `comptime`
member, leave a struct with no choice between them, so "trait method
requirement 'f' has conflicting default implementations in 'P' and 'Q'" and
its form for a member are `traitConformance`: the struct lacks a member of
its own (#2057,
[the rule](../../tests/sweep/trait-inheritance/README.md#rule)). A trait that
inherits a struct is `traitConformance` as a struct that does is. "cannot
bind type 'M' to trait 'Copyable'" is `typeMismatch`, the class of a type
argument that does not meet its bound.
