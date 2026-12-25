# Current decisions: conformance, classes of error

This page continues [conformance.md](conformance.md) with the classes of
the model's `CheckError` that the compiler's diagnostics map to, by the
patterns of `tests/conformance/diagnostics.json`. Every pattern for a
message that quotes a name of the program's is matched whole and comes
before every loose pattern ([conformance.md](conformance.md#the-suite), #271).
A message that no pattern matches records with no class until a PR adds
an anchored entry for it; 19 loose fallbacks that no recorded rejection
reached are gone (#274).

## An implicit move that aliases its result

The message "aliasing values passed mutably to 'move' argument and
constructed as a result in implicit move constructor of 'T'" is
`argumentExclusivity`, like the same conflict in a named call (#158).
The pattern matches the whole message with a slot for the type name.
See [moving into part of the source](semantics-error-order-place.md#moving-into-part-of-the-source)
for when the conflict is reported.

## A declaration the compiler refuses before it checks it

The compiler reports "'__init__' must be a method" for a free function
named `__init__`, and "'__deinit__' must be a method, not a global
function" for one named `__deinit__`, before it checks any body. One
pattern anchors both messages to one class, `notAMethod`, which the
specification reports for either name. The messages of a missing `main`
or of one of the wrong shape are recorded in
[the entry point](conformance-classes-main.md).

## Unknown fields and methods

See [unknown names and attributes](conformance-classes-names.md) for
`unknownVariable` on a read or a call and `unknownAttribute` on a
missing field or method.

## Initializations that fit no initializer

See [initializations](conformance-classes-init.md#initializations-that-fit-no-initializer).

## Values returned where `None` is expected

"cannot implicitly convert 'T' value to 'None' in return value" is the
compiler's error for `return e` in a function that returns nothing,
where `e` is not `None`. The human ruled on 2026-11-30 (#207) that it is
`typeMismatch`, like the message's other forms: `diagnostics.json` adds
the suffix " in return value" to that pattern. What the model accepts
there is in
[semantics-parser.md](semantics-parser.md#the-parser-and-the-driver).

A bare `return` in a function whose result is not `None` gives `None`,
which the compiler converts to the result type: "cannot implicitly convert
'None' value to 'T'", the same pattern without the suffix, and
`typeMismatch`. The model reports `typeMismatch` of the result type from
`None` (#446), at the statement, in the type tier. `invalidReturn` keeps
the shape the compiler rejects at the declaration, including an
`__init__` that declares a result (#437). On 2026-12-01 the human ruled
that the same class covers an in-place method's result (#200).
The whole message `'__iadd__' result type must be elided (or None)`
matches the existing pattern for any method name. An explicit `-> None`
is accepted.

On 2026-12-12 the human ruled that
`'__mlir_i1__' result type must be __mlir_type.i1` is also
`invalidReturn` (#1172). The pattern matches that whole message.
The error concerns the declared result even when the body is `pass`.

A value returned from an `out self` initializer
is converted to the struct's own type, as from any value whose type
differs: `typeMismatch`, `noMatchingInit` for a list literal, and the
copy's own class for a place (#437).

## Calls that fit no overload, and methods a type lacks

The compiler gives "no matching method in call to 'NAME'" for a call of
a method or an operator with several overloads that none fits, whatever
the misfit, a wrong number of arguments included. On the pinned nightly
these are an operator whose left operand is an integer literal, or an
expression made only of them (`1 + True`, `(2 * 3) // b`, `1 + s`), an
index of a list or an array that is no `Int` (`xs[True]`, `a[b]`, also
as the target of an assignment), and a list's `pop` (`xs.pop(True)`,
`xs.pop(0, 1)`, and `pop` of a list that may not change, such as a `read`
parameter or `xs^`). A method with one overload names the misfit, "invalid
call ... cannot be converted", and keeps `typeMismatch`: `append`, a
struct's method, an operator of an `Int` that is not a literal, an
operator of a `Bool`, and an index of an `Int`. `diagnostics.json` maps
the message, matched whole, to `noMatchingMethod`, and the model reports
it for each of these calls. The human ruled this on 2026-11-20 (#88,
#169), as #46 did for `noMatchingInit`. A literal of `Int`s of the wrong
length still fails SIMD's constraint first, `noMatchingInit` (#169).
A call `p.m(…)` of a program's own overloaded method that fits none of
its declarations gets it too, and the model reports `noMatchingMethod`
for it (#417).

The compiler gives "'T' does not implement the '__X__' method" for an
operator whose operand's type lacks its method: `+`, `-`, `*`, `//`,
`%` and negation of a `Bool`, of an array or of `None`; `-`, `//`, `%`,
ordering and negation of a list; every operator of a struct that neither
declares the method nor gets it from a trait; and `__bool__` of a struct,
an array or `None` under `not`, `and` or `or`, either operand of the last
two. It gives the same for a call of a variable, whose type lacks
`__call__`: within its scope a variable or a parameter named like a
function, `len`, `range`, `print` or a struct hides it in a call, and the
arguments are typed without the hidden function's signature. A method
call `p.f(…)` of a field `f` whose type lacks `__call__` gives it too,
once the arguments are typed (#196).
`diagnostics.json` maps the message, matched whole, to `missingMethod`,
and the model reports it in each of these cases. The human ruled this on
2026-11-20 (#176).

A struct that declares the method is called instead, and so is the
`__call__` of a variable's struct, which hides a function, `len`, `range`,
`print` or a struct of its name (#191,
[semantics-operators.md](semantics-operators.md)): a misfit of its
arguments is reported as an ordinary call reports it, and the suite's
`structs/operator_method_*`, `structs/call_method*` and
`rejected/operator_method_*` and `rejected/call_method_*` programs pin
it. A call that leaves out a required argument, of a function, a method
or `__call__`, is `arityMismatch`: `diagnostics.json` maps the
compiler's "missing required argument", matched whole, to it. The human
ruled this on 2026-11-20 (#209). A call with more positional arguments
than its callee takes is `arityMismatch` too: the compiler's "invalid call
to 'F': unexpected argument" is matched whole and placed with it, above
the loose patterns, since a callee's name such as `` `cannot mutate` ``
would match one of them. The suite's `rejected/unexpected_argument_named_like_other_errors`
pins it. The human ruled this on 2026-11-22 (#219). An operator method
declared with the wrong number of operands, `self` among them, such as
`__add__(self)` or `__bool__(self, k: Int)`, is `arityMismatch` too:
`diagnostics.json` maps "'__X__' requires N operands", matched whole and
accepting "operand", to it. The human ruled this on 2026-11-21 (#214).
The same class covers "requires at least 2 operands" and "requires at
most 3 operands" on `__pow__` and `__ipow__`, matched whole (human
ruling of 2026-11-30 on #215). `__rpow__` requires exactly two.

[Default comparison methods](semantics-comparison-traits.md) are present
when the struct declares the corresponding trait (#194). A variable also hides
a type of its name in a type, as the next section says.

Both patterns come first in `diagnostics.json`, since each message holds
a name of the program's, a type or a method, that a later pattern could
match. The compiler finds both errors when it types the operands, before
any read. The model's order is in
[semantics-error-order.md](semantics-error-order.md#calls-and-initializers).

The struct tests that part 2 of #191 accepts give the compiler's order
across the tiers since part 4 of #96
([semantics-operators.md](semantics-operators.md#methods-that-a-struct-declares)).

Rejected: mapping either message to an existing class, `noMatchingInit`,
`typeMismatch` or `unknownAttribute`, which would merge errors that the
compiler tells apart.

## Calls that two overloads fit equally well

The compiler gives "ambiguous call to 'NAME'" for a call of a program's
own overloaded function or method that two declarations fit equally
well, such as `f([1, 2])` with `List[Int]` and `Array[Int, 2]`
overloads, `f(a + 1)` with `x: Int` and `var x: Int` ones, or `f()` with
`def f() -> S` and `def f(out r: S)`. The human ruled on 2026-12-10
(#761) that `diagnostics.json` maps it, matched whole, to a class of
its own, `ambiguousCall`, which the model reports for a call `f(…)`,
`p.m(…)` or `S.m(…)` of such a name. As for a call that no overload
fits, each argument's own error comes first: `f(g(1, 2))` is
`arityMismatch` of `g`. Rejected: `noMatchingInit` for a function and
`noMatchingMethod` for a method, which would agree when the model finds
no candidate where the compiler finds two, and leaving the message
unmapped, which kept such programs outside the subset.

## Violated constraints

The compiler gives "invalid call to 'NAME': violated constraint" for a
call whose constraint on the parameters of the callee's type fails, with
a note that names the trait, such as "expected 'conforms_to(T,
Equatable)'". Two arrays compared whose element type does not conform to
`Equatable`, or to `Comparable` to order them, give it: arrays of `None`,
of a list ordered, and of a struct without the conformance; so does `==`
on lists of such a struct. `diagnostics.json` maps the message, matched
whole and first, to one class, `violatedConstraint`, from the message
alone. The human ruled this on 2026-11-20 (#166, option A). The model reports it for arrays of `None` and arrays of lists
ordered, from the operands' types before it reads them
([semantics-comparisons.md](semantics-comparisons.md#comparisons-of-arrays-and-lists));
direct comparisons of struct sequences come with #166, and
lists of `None` with `None` as a type (#183). The model reports it too for
`.copy()` of a list or an array whose element type cannot be copied, at
any depth: the compiler finds `copy` and its constraint on the element type
fails, "expected 'conforms_to(T, Copyable)'", where a struct that cannot be
copied has no `copy`, `notCopyable` (#428).

The human ruled on 2026-12-13 (#1029, #239) that the numeric constraint
on `range(True)` also gives `violatedConstraint`. Match “function
instantiation failed: constraint failed: ” with either “range requires a
numeric dtype” or “the SIMD type must be numeric”, as a whole. The notes
differ between optimization levels, so tests cover both directly.
`range(3, True)` and `List[Int](range(True))` fail earlier with
`noMatchingInit`.

Rejected: one class per trait. The runner keeps a note only for
"function instantiation failed", so a pattern cannot see which trait is
missing, and the human did not approve a runner change.

## Types that name no type

The classes of a type whose name is no type of the program, one that a
variable hides and one that names no declaration, and of a struct's
unknown trait, are recorded in [types of names](conformance-classes-types.md).

## Structs that break a declared trait

A struct that breaks a rule of a trait it declares is `traitConformance`;
the messages are recorded in
[structs that break a declared trait](conformance-classes-traits.md).

## Variables declared again

The `duplicate` class covers local names, repeated signatures of
functions, methods, initializers and destructors, and fieldwise
initializers. The messages and their priority are recorded in
[redeclaration diagnostics](conformance-classes-redefinitions.md).

## Reads of the discard pattern

`_` names no variable: `_ = e` and `var _ = e` discard `e`'s value
(#250, #399). A read of `_`, by an expression, `_ += e` or `_.f = e`,
is "cannot read from discard pattern '_'". The human ruled on
2026-12-01 (#399) that `diagnostics.json` maps it to `unknownVariable`,
the class the model reports for a name that nothing declares, matched
whole with `_` a name slot like any quoted name; the rejected
alternatives were a new class, and no class with a `#guard` test. The
compiler reports it where it resolves names, before any ownership error,
as the model does for an unknown name. `_: T = e`, `var _: T = e`,
`_: T`, `var _: T` and `ref _ = e` declare nothing either, and `var _`
alone is the same error (#401, #756). A free function, a struct or a
field named `_` is a [syntax error](conformance-parse-rejections.md)
(#770). A method may be named `_`. In a type or a conformance, `_` is
a read of the discard pattern, `unknownVariable`.

## Subscripts of types that cannot be indexed

A subscript, read or assigned, of a `Bool`, of `None` or of a struct
that declares neither `__getitem__` nor `__setitem__` is "'T' is not
subscriptable, it does not implement the `__getitem__`/`__setitem__`
methods". `diagnostics.json` maps it, matched whole and first, to
`notAList`, as the model reports it. The human ruled this on 2026-11-20
(#182). The compiler reports it before any error in the index or in the
assigned value, and so does the model (#227, #96 part 10).

A subscript, read or assigned, of a struct that declares `__setitem__`
but not `__getitem__` is "'T' has '__setitem__' but no '__getitem__'
method", reported once its receiver is typed, before its index, the
assigned value and a later pass's errors. `diagnostics.json` maps it,
matched whole, to `missingMethod`. The human ruled this on 2026-11-25
(#296); a class of its own and leaving it unclassed were rejected. The
model reports it for `p[i] = v`, `p[i] op= v` and a read of `p[i]`
(#296, #298). A subscript of a struct that a getter returns, read or
assigned to through its setter, is still `notAList` in the model
(#198, #310).

## Struct declarations

The classes of a struct that its declaration alone rejects, a `Copyable`
struct whose fields cannot be copied and a struct on a cycle of fields,
are recorded in [struct declarations](conformance-classes-structs.md).

## Calls and statements that may raise

On 2026-12-15 the human chose `raisingCall` (#974) for a call that may
raise in a context that cannot, and for a forbidden `raise` statement.
A bare rethrow requires an active handler. The rule replaces the
temporary exclusion under #938. Match the complete diagnostics in
`tests/conformance/diagnostics.json`. A type mismatch in an argument
still comes first.

## Type parameters that cannot move or end

On 2026-12-16 the human ruled two classes of their own for the body of a
generic function (#1333): `notMovable`, a transfer `x^` of a value of a
type parameter whose bound does not give `Movable`, and
`missingExplicitDestruction`, such a value whose bound does not give
`Deinitable` left where it would be destroyed. Both apply even when every
call passes `Int`, since the body is checked once against its bounds.

## A keyword that names no parameter

On 2026-12-21 the human ruled a class of its own for an argument given by
a keyword that fills no parameter (#1740): `unexpectedKeyword`, for
"unexpected keyword argument 'x'". The same words about a parameter in
square brackets take it too, and so does a keyword of a subscript that
names the parameter of the new value. A missing argument and a positional argument
too many stay `arityMismatch`.

## A context manager that `__enter__` consumes

A `with` on a value whose type has an `__exit__`, and an `__enter__` that
takes `var self` or `deinit self`, has a class of its own (#1821):
`consumingManager`, for "context manager of type 'X' defines a consuming
__enter__ method as well as an __exit__ method". On 2026-12-23 the human said
that the name of an error class needs no ruling. It is an error of the type
phase, found once the manager is typed, before the errors of the target and
the body.

## Errors of compile-time code

See [compile-time code](conformance-classes-comptime.md) for the classes
that only such code has, and for the messages it shares with older classes.

## Patterns and types with cases

On 2026-12-23 the human left the names of new classes to the agents. The
errors of `match`, `enum` and `union` (#1810) got four, by what is wrong in
the program:

- `invalidPattern`: a pattern that is none, that no value of the type can
  match, or whose sides of `|` bind different names. So is `var` or `ref` in a
  `comptime match`.
- `invalidCase`: an `enum` or a `union` that declares a case, a field or a
  member that it cannot have.
- `caseWithoutType`: `.c` where no type is expected.
- `guardFallsThrough`: a `guard` whose `else` block can reach its end.

A class for each message was rejected: there are about 30, and most say one
of these in other words. An error that has a class elsewhere keeps it, such as
`unknownAttribute` for a case or a field that the type lacks, `duplicate`,
`recursiveStruct` and `uncopyableField`. A field named twice in a struct
pattern has the message of a repeated keyword, which has no class yet.

## Calls of one C function that differ

`conflictingSignature` is a class of its own (#1907), for "existing function
with conflicting signature" and "existing function with conflicting
attributes": two calls of one C function that pass or take values of
different kinds. No older class says the same, since each call alone is
right. It is the last error that the compiler finds.

## Errors of decorators

The human leaves the names of classes to the implementer since 2026-12-23
(#1819). `invalidDecorator` is a decorator on a declaration that cannot have it,
one with arguments that it does not take, and one that contradicts another, as
`@always_inline` beside `@no_inline`. The compiler has a message for each decorator;
they are one class, since each says that the decorator is wrong there.
`inlinedRecursion` is "function has recursive call to 'always_inline' function".
Two exported functions of one symbol, "invalid re-export of f", are
`duplicate`. The messages of `@always_inline("builtin")` about the body of its
function, and those of the decorators that the model does not have, record no
class.

## Chained comparisons

A chain whose comparisons give different types, "comparison result types of
chained comparison must match", and one whose type is not passed by value,
"does not currently support memory-only return types", are `typeMismatch`
(#1819).

## Errors of capture lists

See [closures](conformance-classes-closures.md).

## Bound List methods

On 2026-12-15 the human chose `unsupportedBoundMethod` for the diagnostic
about member method closures (#935), applied to the List methods as
their tickets model them. An unresolved argument pack of `print` keeps
the class `typeMismatch` (#197). An assignment to a method requires a
mutable place.

## String units

On 2026-12-13 the human chose separate classes for the UTF-8
ambiguities of [length](https://github.com/pmatos/mojo-grimoire/issues/238#issuecomment-7681947856)
(`ambiguousStringLength`) and [ordinal position](https://github.com/pmatos/mojo-grimoire/issues/238#issuecomment-7682178062)
(`ambiguousStringIndex`) in #238. A byte count is explicit in
`s.byte_length()`. The length class covers `len(s)` and `s.__len__()`.
The index class covers a positional integer index in a read, a
reference binding or an assignment. A Boolean index already fails
overload resolution with `noMatchingMethod`.

On 2026-12-16 the human [chose `ambiguousStringSlice`](https://github.com/pmatos/mojo-grimoire/issues/238#issuecomment-7763584340)
for contiguous String slices, including assignments (#238, #1289).
A strided read gives `noMatchingMethod`. The patterns match each
complete diagnostic, including the examples of explicit units.
