# Diagnostic patterns

[`diagnostics.json`](diagnostics.json) maps the compiler's first error
to a class of the model's `CheckError`. The first matching pattern wins.
A topic with many messages has a file of its own, `diagnostics-TOPIC.json`, such
as [`diagnostics-lifecycle.json`](diagnostics-lifecycle.json),
[`diagnostics-patterns.json`](diagnostics-patterns.json) for `match`, `enum` and
`union` (#1810), [`diagnostics-closures.json`](diagnostics-closures.json) for
capture lists (#937), or [`diagnostics-names.json`](diagnostics-names.json) for
names of types and functions that stand as values (#1597). Its patterns match
whole messages and come before those of `diagnostics.json`, so that each file
stays within the size budget.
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
unexpected keyword argument 'uninitialized'` (`unexpectedKeyword`).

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
  So does `'T' does not conform to 'Iterable'; add conformance to use in a 'for' loop`, which the
  compiler says of a loop when `__iter__` returned a `T` without a `__next__` (#1825).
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
  “must be integral”, for a float given to a function of `std.bit`, and the
  note on a `prefetch` for writing of a place that is read-only, are the
  same (#1906).
- An `Atomic` that is read with a release ordering or written with an
  acquire ordering gives `'pop.load' op invalid atomic ordering 'release'`
  and the like, without a function's name, and `violatedConstraint` (#1906).
- The errors of the template of a literal's `format`, each a note on a
  failed function instantiation (“constraint failed: Index 2 not in
  \*args”, a single curly brace left unclosed, mixed indexing, a missing
  argument or a bad conversion flag), give `violatedConstraint` (#238).
- Passing a `String` to `external_call` gives `violatedConstraint`, by the
  exact note on the failed function instantiation (#1907).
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
  “expected a trait for the second argument”, for a struct as the trait of
  `conforms_to`, gives `traitConformance` too (#1945).
- The messages of a list of traits whose conditions do not agree give
  `traitConformance` (#1945): “constraint for 'L' does not imply constraint
  for ancestor trait 'K'”, “ancestor trait 'K' is reached via multiple
  inheritance paths with different constraints” and “trait 'K' appears
  multiple times in the conformance list with different constraints”.
- The messages about `not K` in a list of traits, about `@explicit_destroy`,
  and about a field that stops a move constructor from being made are on
  the page of [trait classes](../../docs/decisions/conformance-classes-traits.md)
  (#2051). “value abandoned without being explicitly destroyed: …”, for a
  value that no variable holds, is `missingExplicitDestruction` too.
- “expected 1 arguments, but this call has 2 arguments”, of `type_of`, and
  “missing required keyword-only parameter” give `arityMismatch` (#1946,
  #1947).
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
  explicitly destroyed: unhandled explicitly destroyed type 'K'”, or any
  other text there, since a struct may give its own (#1945), for a
  variable, a value or an `(expression temporary)`, or for a list, an array,
  a tuple or an `Optional` that holds such a value, gives
  `missingExplicitDestruction`: the two classes the human ruled on
  2026-12-16 for a type parameter's value moved without `Movable` or left
  to be destroyed without `Deinitable` (#1333).

[Names and types](diagnostics-names.md) and the messages of tuples,
keyword arguments and `Dict` are on a page of their own.

## Inline MLIR

[`diagnostics-mlir.json`](diagnostics-mlir.json) maps the messages about `__mlir_op`,
`__mlir_attr` and `__mlir_type` (#2505):

- A wrong type of an operand or of the result, and a constant that is no index, give
  `typeMismatch`. So does `cannot load non-register passable type into SSA register`, which
  the compiler says of an operand such as a `String` or a list.
- A wrong number of operands and a missing attribute give `arityMismatch`.
- An operand by name and an attribute that the operation lacks give `unexpectedKeyword`.
- A `_type` that is no type gives `valueAsType`, and a call of an MLIR type `noMatchingInit`.

A text that MLIR cannot read, an operation that does not exist and a parameter as the
attribute `value` have no class.
