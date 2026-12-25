# Current decisions: conformance, initializations that fit no initializer

This page continues [the error classes](conformance-classes.md) with the
diagnostics of an initialization that no initializer of its type takes,
and of a literal whose elements do not convert where it stands.

## Initializations that fit no initializer

The compiler gives one error, "no matching function in initialization",
for every initialization whose arguments fit none of the type's
initializers: it tries each one and reports only that none fits. That
covers a construction `S(…)` with a wrong number of arguments, a wrong
one, or a value that is not a place, or cannot change, passed to a `mut`
parameter, whether `S` is `@fieldwise_init` or has its own `__init__`; a
literal whose length does not fit the list or array it initializes, or
that initializes a struct or a `Bool`; and
`List[T](e1, …, en)` with arguments, but for one list or array of `T`
that can be copied (#103) and for `range(…)` of `Int` arguments with `T`
an `Int` (#121). The model reports
all of them as one class, `noMatchingInit`. Since the 1.4 nightly an
element that does not convert to the elements of the list, the array or
the `Int` that a declaration, an assignment or a `return` initializes is a
type mismatch at that element instead, each element typed and converted
in turn (#1397). An array literal among those elements with the wrong
length is `noMatchingInit` once its own elements are typed, before the
next element: `var q: List[Array[Int, 2]] = [[1], nope]` is
`noMatchingInit`. `diagnostics.json` maps "no matching function in
initialization", matched whole, to `noMatchingInit` alone. The human ruled this on
2026-11-16 (#46), following the precedent of `unknownAttribute`.

The compiler gives a second message for the same misfit when the one
argument has the type it initializes: "cannot construct 'T' with itself,
you can remove the constructor call". `List[T](xs)` from a `List[T]`
whose elements cannot be copied gives it, where an array or a literal
of them gives the first message. `diagnostics.json` maps the second
message, matched whole too, to `noMatchingInit` (#103), so that the
checker need not tell a list source from an array source. It is the first
pattern tried, since it holds a type name that a later pattern could
match, such as a struct named `immutable_box`.

The pinned nightly gives a third message for a literal of `Int`s of any
length but 1 where an `Int` is expected: "function instantiation failed",
with the note "constraint failed: expected N elements in the SIMD list
literal, found M" (D-0005). `diagnostics.json` maps it, matched whole with
its note, to `noMatchingInit` (#160); a failed instantiation with any other
note does not match it. The nightly gives it in every position, a
converted argument or operand too, so the model reports `noMatchingInit`
there as well (#154). The exceptions are operands that the nightly never
instantiates. At `-O1` and above it drops the right operand of `or`
after a variable that holds `True`, a compiler bug (D-0014), and also
the right operand of `and` after a variable that holds `False`, and a
dead `if` branch. At every level it drops the operand after a literal
`True or` or `False and`, and there the model accepts them too (#346). It
rejects the others, as `-O0` does (D-0014). A literal whose elements are not all `Int`s gives
the first message where it initializes the `Int`, and "cannot be converted
from list literal" where it is converted (#153). The table of positions is
on [semantics-lists.md](semantics-lists.md).

It gives a fourth, "no matching function in call to 'NAME'", for a call
that fits no overload of a function, a wrong number of arguments
included: `List[T](range(…))` whose arguments fit no form of `range`,
and `len` of a `Bool`, `None` or a struct without `Sized`. Which of the two
messages a `range` misfit gets depends on whether every argument
converts to the first's type, which the model does not follow. The human
ruled on 2026-11-19 (#121) that `diagnostics.json` maps it, matched
whole, to `noMatchingInit`, and on 2026-11-20 widened it to any name
(#190). It is tried first, as the name could match a later pattern. A
call of a program's own overloaded free function that fits none of its
declarations, and `S.m(…)` of an overloaded method through its struct,
get it too, and the model reports `noMatchingInit` for them (#417).

It gives a fifth, "MLIR type 'None' must be created with an MLIR
operation, not constructor syntax", for a list literal where `None` is
expected: returned from a function that returns nothing, or initializing
a variable or a place of type `None`. The compiler tries `None`'s
initializer with the elements, as for any type (#46), and `None` has
none. The human ruled on 2026-12-02 (#438) that `diagnostics.json` maps
it, matched whole with the type a name slot, to `noMatchingInit`, so
`return [1, 2]` there is `noMatchingInit` as `var u: None = [1, 2]` is.
The literal's own elements are typed first, so `return [nope]` is still
`unknownVariable`. Each of the five messages reaches only that class.

Ordinary calls keep their classes, since the compiler names the misfit
there: `typeMismatch` and `arityMismatch`. So does a literal passed to a
function or a method, which the compiler converts and reports as "cannot
be converted from list literal", and a literal with no expected type whose
elements differ, which it reports as "not compatible". So does a mutable
place of the wrong type passed to a `mut` parameter, of a function, a
method or a nested call, which the compiler reports as "l-value of type
'T' cannot be converted to reference of type 'U'", and a place of the
wrong type passed to a `ref` parameter, "cannot be converted from 'T' to
ref 'U'" (#865). An immutable place of the wrong type passed `mut` gets
"must be mutable", `immutablePlace`: the compiler checks that the place
may change before its type, and the model does too (#884). An ownership error, such as `implicitCopy` or
`uninitializedUse`, keeps its class, and so does an error inside an
argument that the model checks before it finds the misfit. Where the
order still differs from the compiler's is in
[semantics-error-order.md](semantics-error-order.md#calls-and-initializers).

A slice subscript on a range fails the ordinary call conversion to
`__getitem__`'s index type (`typeMismatch`, #239). The whole diagnostic
names the slice literal, parameter `idx` and type `I`. It can end there
or add that `ContiguousSlice` or `Slice` does not conform to `Indexer`.

Rejected: leaving the message unclassified, which the suite counts as a
disagreement, so that these programs could never be compared; and letting
one message accept several classes, which loosens the comparison.

## Conversions after candidate selection

The whole diagnostic “TODO: function type conversions between closures
not supported yet” gives `typeMismatch` (#932, #1413), including in a
literal or an initializer. A failed instantiation when binding a place
to a wider function type gives the same class. Its rebind note starts
with “note: error:” and identifies the incompatible input and result
types. The runner keeps this note with the failure before treating any
later error as separate. A failed instantiation alone has no class, unless
its note says that [code failed at compile time](conformance-classes-comptime.md).
