# Current decisions on comparison traits

This page continues [struct operators](semantics-operators.md). On
2026-11-20 the human chose support for the comparison defaults of
`Equatable` and `Comparable` (#194), with the pin as reference. Rejecting
conforming declarations as outside the subset was the alternative. The
declaration alone determines conformance. Declaring a method called
`__eq__` without the trait gives the struct that method alone.

## Defaults

The comparison signature takes two `read` parameters of the struct's
type and returns a `Bool` by value. An `out` result has the same effect
as a return type and contributes no operand (#215). A declaration with
that signature replaces its own default. A method with only `self`
and an `out` result keeps its `arityMismatch` diagnostic because the
operand count is checked before competing overloads are renamed.

A method of another valid signature competes with
the default at a source call, with the same argument scoring as other
overloads. For example, a `var self` method can win on a temporary where
the `read` default wins on a variable. Two equally good candidates give
`ambiguousCall` unless the operator has a unique reflected match. For
example, with a `mut self` overload, comparing two mutable variables
is ambiguous but comparing one to a temporary on the right can use the
reflected default. A named call has no reflected alternative. The subset's boundary for multiple source declarations
of a special method stays in place (#417).

- `Equatable` supplies equality by comparing fields in declaration order
  until the first unequal pair. An empty struct compares equal. The
  default `a != b` negates the equality implementation selected for the
  trait, including a user override.
- `Comparable` inherits `Equatable` and requires `__lt__`. The expressions
  `a > b`, `a <= b` and `a >= b` use `b < a`, `not (b < a)` and
  `not (a < b)`, respectively. An override of `__gt__` has no effect on
  either non-strict comparison.

`Parse.supplyComparisons` adds the default methods after resolving
`Self` and before inference. The new methods follow the original
declarations in member order. Named calls and operators thus dispatch
through the same methods. Validation checks the required ordering
signature after the source members, even when no comparison is used.

## Field and element equality

`Int` and `Bool` conform. A list or array conforms when its element type
does. A struct conforms by declaring either trait. Equality on a sequence
field checks lengths and compares elements from the start until a pair
differs. A list read from the same place on both sides is equal to
itself, and no element is compared: `a == a` calls no `__eq__` of the
elements of `a`'s list fields, while an array field still compares its
elements (#1397). Derived field comparisons and sequence element comparisons test
for a difference with `__ne__`. Searches invoke the declared or derived
`__eq__` with the left value as receiver, borrowing both operands.

The field requirement applies when the derived method is instantiated.
An override can compare fields without requiring their types to conform.
A caller can also construct the struct without instantiating equality.
A [list search](semantics-list-methods.md) or an
[array search](semantics-array-methods.md) needs the element's
conformance once the arguments match. Searching a list also
instantiates iteration, which requires copyable elements. Comparing a
list through the trait borrows its elements, which need not be
copyable (#1397). The [error classes](conformance-classes-traits.md) distinguish
these requirements (#194, #1178). Direct array and list comparison
operators on struct elements remain part 3 of #166.
