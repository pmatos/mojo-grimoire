# Diagnostic patterns: names and types

This page continues [diagnostics.md](diagnostics.md), which gives the
rules of the patterns.

## Names and types

- `invalid redefinition of 'V'` gives `duplicate` for a variable declared
  again in its scope by `var` or `ref` (#134).
- Four other messages match whole and give `duplicate` (#319, #449, #761).
  - `'S' has an explicitly declared fieldwise initializer` reports an
    explicit `__init__` that repeats the one `@fieldwise_init` synthesizes.
  - `redefinition of function 'F' with identical signature` reports two
    functions, or two methods of the same struct, with the same parameter
    types and conventions.
  - `redefinition of function 'F', cannot overload on argument conventions`
    reports matching parameter types and kinds of conventions, but
    different conventions such as `imm` and `mut`.
  - `redefinition of function 'F', cannot overload on return type` reports
    a pair that the result types alone would distinguish, whatever the
    conventions.
- `module does not contain a 'main' function` gives `noMain` for a program
  with no free function `main`. The pattern spells out `'main'`, which
  names no declaration of the program (#319).
- `'main()' does not accept arguments; remove them` gives `noMain` for a
  `main` with parameters, and `'main()' does not return a value; remove
  the return type` for one with a result. Each pattern has a name slot for `'main()'`,
  since the check of quoted names accepts only words spelled out (#1399).
- `'deinit' convention is only valid on struct method arguments` gives
  `invalidConvention` for a `deinit` parameter of a free function,
  `main` included (#1399).
- `cannot read from discard pattern '_'` gives `unknownVariable` on
  reading `_`, including `_ += e` or `_.f = e`. Neither `_ = e` nor
  `var _ = e` declares a variable. The pattern matches the whole message
  with a name slot for `'_'` (#399).
- Outside a struct, `'Self' type may only be used inside a struct, trait,
  or extension` gives `unknownVariable` for a type, a value or a call.
  In a conformance list, `'Self' type is not available in this context`
  gives the same class. Both patterns match the whole message and spell
  out `'Self'`. See [Self in a type](../../docs/decisions/conformance-classes-types.md#self-in-a-type)
  (#203, #1000).
- `cannot use a dynamic value in type specification`, `cannot use a
  dynamic value in type parameter` and `cannot use a dynamic value in a
  parameter list` match whole and give `valueAsType` when a variable
  or parameter hides the type name (#193). The separate whole message
  `cannot use a dynamic value in subscript` gives the same class for
  a successful inner subscript in a type position
  ([#1522](https://github.com/pmatos/mojo-grimoire/issues/1522#issuecomment-7771683540)).
- Names of the wrong kind where a type is expected follow one rule,
  recorded in `tests/sweep/error-classes/` (#1596): the class says what
  is wrong with what the name denotes. `'X' parameter 'P' has 'A' type,
  but value has type 'B'` and `cannot convert function to non-function
  type 'T'` give `typeMismatch`, for a value of the wrong type in a
  generic's parameter list, as a function's name in `List[f]` (#1389).
  `cannot form a reference to overloaded declaration of 'f'` gives
  `ambiguousCall`, for an overloaded name where one is needed. `cannot
  access instance field 'a' directly`, its `method` and `comptime` forms
  and `unqualified access to struct parameter` give `unknownVariable`, for
  a bare member. `struct fields do not support trait types; …`
  gives `invalidType`, and so does `'Array[_, _]' is not concrete, use
  '[]' to bind missing parameters`, a generic type of the prelude written
  as a type without its parameters, as its `'Some' is not a concrete type`
  form (#1596). `cannot use a dynamic value in call argument` gives
  `valueAsType`, like the other dynamic values in a type (#1553).
  `unnamed argument must be positional-only` gives `invalidType`, like
  `unnamed argument cannot follow named argument` (#1436).
- Tuples and `Optional` (#1332): a dynamic value in an index of a tuple
  gives `valueAsType` and `cannot declare 'a' without a contextual type
  from its initializer` `invalidType` (ruled 2026-12-16). By the rule of
  #1596, `(A, B)` as a type gives `valueAsType`, `cannot unpack value of
  type 'T' into N values` `typeMismatch`, and an unexpected or missing
  parameter of a type `arityMismatch`.
- `unexpected keyword argument 'x'` and `unexpected keyword parameter 'x'`,
  alone or after `invalid call to 'f': ` or `invalid indirect call: `, give
  `unexpectedKeyword`, the class that the human ruled on 2026-12-21 (#1740).
  So does `keyword argument 'x' may not be specified in the index list, it is
  needed for the new value`.
- A `with` whose manager has an `__exit__` and an `__enter__` that consumes
  it gives `consumingManager` (#1821).
- `Dict` and `Set` (#1770): braces with no type to build give
  `invalidType`, and an unfit element or key `typeMismatch`.

## Extensions of a struct

`diagnostics-extensions.json` holds three messages of an extension's head
(#2503). `can't find a struct named 'N'` gives `unknownVariable`, also when
`N` names something else than a struct, since the search is for structs only.
`conformance messages are only supported on structs` and `a struct must be
register passable in order to inherit from a register passable trait` give
`traitConformance`, as the other messages about a list of traits do.
