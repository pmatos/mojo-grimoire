# Diagnostic patterns

[`diagnostics.json`](diagnostics.json) maps the compiler's first error
to a class of the model's `CheckError`. The first matching pattern wins.
When instantiation fails, the first error includes the note naming the
failed constraint.

The [suite rules](../../docs/decisions/conformance.md#the-suite) explain
how the runner records diagnostics. The [class decisions](../../docs/decisions/conformance-classes.md)
give the rulings behind the mappings. The examples below group the
messages by topic. The JSON array gives their matching order.

## Matching messages that quote names

A message can quote a program's variable, field, argument, function,
method or type name. A loose pattern searches anywhere in the message.
It could mistake a `mut` parameter named `uninitialized` or a function
named `immutable` for the cause of the error (#219, #271, #351).

- Match the whole message with one `^...$` pattern. Keep alternatives
  inside groups and put every pattern with a name slot before the
  first loose pattern.
- Use `'.*'` for each quoted name. A name can itself contain a `'`,
  as in the backtick identifier `` `it's immutable` `` or the string
  parameter in `Tag["it's immutable"]`. Fixed words such as `'main'` in
  the error for a missing `main` function need no name slot (#844).
- Only recorded messages that quote no name reach a loose pattern,
  such as `attempt to resolve a recursive reference to declaration`
  without a name. Where a loose pattern needs a wildcard, `[^']*`
  keeps it from spanning a quoted name.

[`scripts/test_conformance.py`](../../scripts/test_conformance.py) runs
the [pattern tests](../../scripts/test_conformance_patterns.py). They
reject a pattern with a name slot, including a bare `.*` that can match
a quoted name, if it lacks either anchor, has a `|` outside a group, or
comes after a loose pattern. They also reject a recorded message that
quotes a name and reaches a pattern without a name slot first.

The suite removed 19 loose fallbacks that no recorded rejection reached
(#274). The runner leaves a new message unclassified unless an existing
pattern matches it. Add an anchored pattern in a PR. The loose `immutablePlace`
pattern used to match the bare word `immutable` in any name (#351).
For example, it matched the callee in `invalid call to 'immutable':
unexpected keyword argument 'uninitialized'`. That message has no class
until the model reads keyword arguments and gives it one of its own (#1740).

## Attributes, methods and operators

- `'__mlir_i1__' result type must be __mlir_type.i1` gives
  `invalidReturn` for a method with one operand (#1172). A wrong
  operand count gives `arityMismatch` first. A free function with this
  name gives `notAMethod` before the result is checked (#1174).
- `'T' value has no attribute 'copy'` comes before `'T' value has no
  attribute 'A'`. Calling `.copy()` on a value that does not conform
  to `Copyable` gives `notCopyable`. The general pattern gives
  `unknownAttribute` for an unknown field or method on any type.
- `no matching method in call to 'NAME'` gives `noMatchingMethod`
  when the arguments, including their count, fit no overload of a
  method or operator. Examples include an operator on an integer
  literal, a list or array index and a list's `pop` (#88, #169).
- `'T' does not implement the '__X__' method` gives `missingMethod`
  for a missing operator method or a call of a variable whose type
  lacks `__call__` (#176). So does `'T' has '__setitem__' but no
  '__getitem__' method`, for both a subscript read and an assignment.
  This error comes before errors in the index or assigned value (#296).
- A `Bool`, `None` or a struct with neither subscript method gives
  `notAList` on a read or assignment. Its message is
  `` 'T' is not subscriptable, it does not implement the `__getitem__`/`__setitem__` methods ``
  (#182).

## Lengths and positions in UTF-8

The four complete messages for String ambiguity contain no program
names. Match the fixed examples and unit choices in each message.

- Both `len(s)` and `s.__len__()` give `ambiguousStringLength`.
- Direct positional indexing like `s[i]` gives `ambiguousStringIndex`.
- Direct positional slicing like `s[a:b]` gives `ambiguousStringSlice`,
  including an assignment to the slice. An explicit integer stride
  fits no getter and gives `noMatchingMethod`.

## Calls and arguments

- [Indirect calls](../../docs/decisions/semantics-function-values.md#indirect-call-diagnostics)
  give the same classes as direct calls. An alias between arguments
  that violates exclusivity, or a conflict with the place where the
  call builds its result, gives `argumentExclusivity`. The message ends
  in `in call` without a callee name. An unnamed argument appears as `''`.
- `invalid call to 'F': missing required argument: 'A'` names the first
  missing argument. `invalid call to 'F': unexpected argument` reports
  extra positional arguments. Both give `arityMismatch` for functions
  and methods, including `__call__` (#209, #219). So does
  `'__X__' requires N operands` for a declaration with the wrong
  operand count, including `self`, as in `__add__(self)` or
  `__bool__(self, k: Int)` (#214).
- `ambiguous call to 'NAME'` matches the whole message when two
  declarations fit a call to a program's own overloaded function or
  method equally well. The human chose `ambiguousCall` on 2026-12-10
  (#761).
- `invalid call to 'NAME': violated constraint` gives `violatedConstraint`
  for a failed constraint on the callee's type parameters. For example,
  comparing two arrays requires an `Equatable` element type for equality
  or a `Comparable` one for ordering (#166).
- `does not conform to trait 'Writable'` in a call to `print`, a
  String's `write` or `format` gives `notPrintable` when the call cannot
  write the value.

## Mutation, moves and references

- `aliasing values passed immutably` gives `argumentExclusivity` when a
  `mut` argument aliases a location passed immutably in the same call.
  A returned reference and the place it points into can conflict this
  way. Moving a value into part of itself gives the same class. The
  [implicit move message](../../docs/decisions/conformance-classes.md#an-implicit-move-that-aliases-its-result)
  names the `move` argument and the constructed result (#158).
- `does not designate a value with an origin` gives `transferFromElement`
  for moving an element out of a list or array, or a value out through a
  `ref` binding. `does not live in a memory location, so it need not be
  transferred` gives it too, for `^` on a value that is no place, such as
  the result of a late getter. `use of invalidated interior reference` gives
  `invalidatedReference` when a reference to a list element is used after
  the list changes.
- `invalid use of mutating method on rvalue` reports a `mut self` method
  called on a value that cannot be changed, such as `p^` or a `read`
  parameter. `value passed to mutable argument 'A' must be mutable`
  reports a `mut` argument that cannot be changed, a call returning an
  immutable reference, or a temporary. These give `immutablePlace` (#81).
- A mutable place of the wrong type passed to a `mut` parameter, or a
  place of the wrong type passed to a `ref` parameter, gives
  `typeMismatch`. Both messages match whole (#865).
  - `invalid call to 'F': l-value of type 'T' cannot be converted to reference of type 'U'`
  - `invalid call to 'F': value passed to 'A' cannot be converted from 'T' to ref 'U'`
    uses the same pattern as the other conventions, with an optional `ref` and space.

## Function value conversions

The whole message “TODO: function type conversions between closures not
supported yet” gives `typeMismatch` (#932). A failed instantiation with
the note “rebind input type 'T' does not match result type 'U'” gives
the same class for a place bound to a wider function type (#1413).
The note belongs to that instantiation only up to the next error.

## Initialization

Five whole-message patterns give `noMatchingInit`. See the
[initialization decisions](../../docs/decisions/conformance-classes-init.md#initializations-that-fit-no-initializer)
for positions where the same expression gets a different message.
Since the 1.4 nightly, an element of a list literal that does not
convert to an expected function type is `cannot implicitly convert 'T'
value to 'U' in collection literal`, which the `typeMismatch` pattern
for conversions takes with that suffix (#1399). Other element types keep
the message without the suffix.

1. `no matching function in initialization` covers a construction with
   wrong arguments and a literal that does not fit its list or array.
   For `List[T](...)` with arguments, the accepted sources are one
   list or array of copyable `T`, or `range(...)` with `Int` arguments
   when `T` is `Int`.
2. `cannot construct 'T' with itself, you can remove the constructor call`
   covers a single argument of the type being initialized, as in
   `List[T](xs)` from a `List[T]` whose elements cannot be copied (#103).
3. `function instantiation failed: constraint failed: expected N elements in the SIMD list literal, found M`
   includes the note for a literal of integers of any length other than
   one where an `Int`, `SIMD[DType.int, 1]`, is expected (D-0005).
4. `no matching function in call to 'NAME'` covers arguments that fit
   no overload of a function, including a wrong number of arguments.
   Examples are `List[T](range(...))` with no matching form of `range`
   (#121), and `len` of a `Bool`, `None` or a struct without `Sized` (#190).
5. `MLIR type 'T' must be created with an MLIR operation, not constructor syntax`
   covers a list literal where `None` is expected, in a return or when
   initializing a declared variable or place. The MLIR type `None`
   has no initializer taking the elements (#438).

Two other errors concern how much of a value has been initialized.

- `'V' is uninitialized at (the implicit )?return from this function`
  gives `uninitializedAtExit` for a `mut` parameter or the `self` of
  `__init__` left partly uninitialized at return.
- `'V' used with all fields manually initialized but without calling an
  '__init__' method` gives `uninitializedUse` for whole use of a struct
  built field by field, the class the compiler gives for a part (#51).

## Struct declarations and traits

- `attempt to resolve a recursive reference to declaration` reports a
  struct holding itself by value or through arrays, directly or through
  other structs. `cannot synthesize fieldwise init because field 'F' has
  non-copyable and non-movable type 'T'` reports such a cycle at a
  `@fieldwise_init` struct's field. `has non-'Deinitable' type` is the
  message of the nightly 1.3.0.dev2026111905 for cycles of list and array
  edges. All give `recursiveStruct`.
  [Cycles of structs](../../docs/decisions/conformance-classes-structs.md#cycles-of-structs)
  lists the cycles the model accepts.
- A struct declaring `Copyable` or `ImplicitlyCopyable` gives
  `uncopyableField` if one of its fields cannot be copied as declared
  (#164). The two messages are
  `cannot synthesize copy constructor because field 'F' has non-copyable type 'T'`
  and `cannot synthesize implicit copy constructor because field 'F' has non-implicitly-copyable type 'T'`.
- A missing requirement of a declared trait, such as a missing
  `__lt__` for `Comparable`, gives `traitConformance` (#194). So does
  `function instantiation failed` with the note that a field prevents
  deriving `Equatable`.
- The same instantiation error with the exact note “constraint failed:
  List iteration requires the element to be `Copyable`.”, or that of
  `Dict` or `Set`, gives `violatedConstraint` (#1178, #1770).
  The [trait diagnostics](../../docs/decisions/conformance-classes-traits.md)
  describe the full messages and their classifications.
- In `for i in range(True)`, the pin reports “constraint failed: range
  requires a numeric dtype” by default and “constraint failed: the SIMD
  type must be numeric” at `-O0`. Either exact note on a failed function
  instantiation gives `violatedConstraint` (#1029, #239). The two notes
  differ, so this program is tested directly and stays unrecorded.
- The numeric types' own constraints on a failed function instantiation
  give `violatedConstraint`, each exact note as a whole: “the SIMD type
  must be floating point” (a float literal given an integer type, as in
  `Int8(3) + 0.5`), “must be an integral type” and “must be an integral
  or bool type” (a shift, `&`, `|`, `^` or `~` of a float), “the type
  must be numeric” and “the SIMD type must be numeric or boolean” (the
  two special float formats), “unsupported type combination”, “a float
  literal exponent requires a floating point SIMD type”, “an integer
  cannot be raised to a floating point power; …” and “a floating-point
  range requires an explicit step; …”. The human ruled them on
  2026-12-16 (#1028, #1331). So do the notes on a float index, on a `List`
  from a float range and on an FP8 range's length.
- The errors of the template of a literal's `format`, each a note on a
  failed function instantiation (“constraint failed: Index 2 not in
  \*args”, a single curly brace left unclosed, mixed indexing, a missing
  argument or a bad conversion flag), give `violatedConstraint` (#238).
- A `TrivialRegisterPassable` struct with a field that is not
  register-passable gives `all members of 'TrivialRegisterPassable'
  struct must themselves be 'TrivialRegisterPassable'`. A destructor
  gives `trivial types must not declare '__deinit__' methods; they are
  trivially destroyable`. Both match whole, with `'.*'` for each quoted
  name so the older `__del__` matches too. The human chose
  `traitConformance` on 2026-11-21 for a struct breaking a trait it
  declares (#217).

- `structs only conform to traits or trait compositions; remove the
  struct type from the conformance list` gives `traitConformance` for a
  struct named in another struct's conformance list. `expected a type, not
  a value` gives `valueAsType` for a function named there (#638, #1596).
- `destructor must not declare 'raises'; remove the 'raises' keyword`
  gives `invalidReturn`, as a special method's other wrong signatures do
  (#976, #1596).
- The messages of trait declarations and generic calls (#1333):
  “'g' parameter 'T' has 'K' type, but value has type …”, an explicit
  type argument that fails its bound, gives `typeMismatch`, as the human
  ruled on 2026-12-16; “unexpected parameter” and “failed to infer
  parameter 'T'” give `arityMismatch`; “no candidates found” for
  `__init__` gives `noMatchingInit`; “cannot define a struct here with
  name 'K'” gives `duplicate`; a trait's `var` gives `invalidType`; and
  “Direct access of trait members is not supported.” gives
  `unknownAttribute`. The [traits feature](../sweep/traits/README.md#diagnostics)
  says why.
- “cannot transfer value into destination, because 'T' doesn't conform
  to 'Movable'” gives `notMovable`, and “'x' abandoned without being
  explicitly destroyed: unhandled explicitly destroyed type 'K'”, for a
  variable or an `(expression temporary)`, gives
  `missingExplicitDestruction`: the two classes the human ruled on
  2026-12-16 for a type parameter's value moved without `Movable` or left
  to be destroyed without `Deinitable` (#1333).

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
  with no free function `main`. The pattern matches the whole message and
  spells out `'main'` because it names no declaration of the program (#319).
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
- `Dict` and `Set` (#1770): braces with no type to build give
  `invalidType`, and an unfit element or key `typeMismatch`.
