# Current decisions on struct conformance lists

This page continues [the parser decisions](semantics-parser.md) with
the traits a struct declares and the properties they give its values.

A struct may omit its conformance list or write `()`. A nonempty list
can end in a comma. Each item joins one or more trait names with `&`.
Parentheses can group compositions on either side of `&`. Commas belong
to the outer list. For instance, `S((Movable & Copyable),)` declares two
traits. In `S((Movable, Copyable))` the inner pair is a tuple value, which
the pinned compiler rejects where it expects a type (#862).

Keep the names in source order, including repeated names. The printer
uses a comma list and omits the empty list. Neither grouping nor the
choice of separator changes [which name is checked first](semantics-error-order-types.md)
or the properties below. The programs in `structs/trait_list_*` and
`rejected/trait_list_unknown` exercise these choices.

- `ImplicitlyCopyable` permits implicit copying. So does
  `TrivialRegisterPassable`, which implies it (#164).
- In the absence of either trait, `Copyable` permits explicit copying.
  With none of the three, the struct has no copying mode.
- `TrivialRegisterPassable` anywhere in the list makes the struct pass by
  value and imposes [requirements on its fields and destructor](conformance-classes-traits.md)
  (#217).
- `not Movable` and `not Deinitable` opt out of the two traits that a struct
  has otherwise. A value that is not `Deinitable`
  [must be destroyed by a call](semantics-explicit-destruction.md) (#2051).
