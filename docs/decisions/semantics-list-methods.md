# Current decisions: semantics, the methods of a list

This page continues [semantics-lists.md](semantics-lists.md) with the
methods of `List[T]`. The human ruled on 2026-12-10 that the model follows
the compiler on every method that it accepts on a list, running it where
the compiler runs it and giving its error where it rejects it (#427).
Rejected: marking the methods beyond `append`, `pop` and `copy` as
outside the subset (exit 3) until they are modelled, which the agents had
recommended; the human chose to model them now.

## The methods modelled

- `append`, `pop()`, `pop(i)`, `__eq__` and `__ne__` (#236), and the
  built-in `len`, which a function named `len` hides (#40), and a variable
  or a parameter in scope too (#176), which calls its struct's `__call__`
  when it declares one (#191). `pop()` takes
  its list `mut`, removes the last element and gives it back as an owned
  value of the element type. On an empty list it fails at run time, as the
  compiler's bounds check does. `pop(i)` removes and gives back the
  element at the `Int` index `i` (#58). Its index is evaluated before the
  list is read, and is checked only at run time: a negative index, even a
  constant one, fails as out of bounds, as the stdlib's `check_bounds`
  does. `pop` has several overloads, so a wrong call of it, a wrong number
  of arguments or a list that may not change included, is
  `noMatchingMethod`, as the compiler reports "no matching method" (#88,
  #169). An index must be an `Int`: an index of a list or an array calls
  `__getitem__`, which has several overloads too, so one that is no `Int`
  is `noMatchingMethod`. A list literal index reports that misfit before
  its elements' implicit copies (#386). A literal of `Int`s of the wrong length, as an
  index or the argument of `pop`, still fails SIMD's constraint
  (`noMatchingInit`, see [semantics-lists.md](semantics-lists.md)). An
  index `xs[i]` made only of integer literals, negation, inversion,
  `+`, `-`, `*`, `//` and `%` is computed when the program is compiled,
  and is rejected when it is negative (`negativeIndex`). `//` and `%` round toward negative infinity
  and give 0 for a zero divisor, as the compiler does.
- `copy()` ([semantics-lists.md](semantics-lists.md#lists), #410, #428).
- `extend(other)` takes the list `mut`, gives `None` and appends the
  elements of `other` in order (#907). A list literal takes the receiver's
  list type, including `[]`. The `var` list overload moves the elements
  without destroying them. So `xs.extend(xs)` needs an implicit copy,
  which fails, while `xs.extend(xs.copy())` doubles the list. Passing
  `xs^` to the same receiver violates argument exclusivity.
  An array of the element type converts to a `Span`. This overload reads
  the array, even when passed as `a^`, and copies its elements. They
  must be `Copyable`. A `List[Int]` also takes one scalar `Int`, which
  is appended as one element. A `Bool` fits no scalar overload, even on a
  `List[Bool]`. A wrong argument type, a wrong argument count, a list
  that may not change or a span of elements that cannot be copied gives
  `noMatchingMethod`. A wrong element inside a literal is also an
  overload misfit. For example, on a list of integers,
  `xs.extend([1, True])` reports `noMatchingMethod`.
  For an existing collection, the 1.4 pin reports `typeMismatch` when
  `extend` selects an overload but cannot convert the argument (#1415).
  Both the list and span overloads select through differences in function
  parameter names, even in nested types. Only the list overload selects
  through adding `raises` or changing a read parameter to `mut` or `var`.
  The reverse changes, a different arity or a different scalar element
  type rule out the overload (`extendShape`, `functions/extend_fit_*`).
  Inference marks the scalar overload and carries the array length in
  the span overload's name (`MojoGrimoire.Parse.sequenceMethodName`).
  Both report the name `extend`. The size lets the span overload use a
  `read` array parameter without introducing a general span type.
- `insert(i, v)` takes its list `mut`, a `read` `Int` and a `var`
  element, and gives `None` (#427). It puts `v` before the element at `i`,
  or at the end when `i` is the length; any other index, a negative one
  included, fails at run time, as the stdlib's bounds check does ("index
  -1 is out of bounds, valid range is 0 to 2" for a list of two).
- `clear()` and `reverse()` take their list `mut` and nothing else, and
  give `None`. `clear` empties the list and destroys its elements, the
  first first, before the call returns; `reverse` destroys nothing.
- `__len__()` gives an `Int` and `__bool__()` a `Bool`, and take their
  list `read`, so a `read` parameter may call them.
- `count(v)` and `__contains__(v)` take their list and `v`, an element,
  `read`, and give an `Int` and a `Bool`. A transfer `p^` passed as `v`
  borrows `p`, as for any `read` parameter (#84).
  The element type must conform to [Equatable](semantics-comparison-traits.md).
  The element is the receiver, `v` the argument, in list order.
  `count` tests every element and `__contains__` stops at the first match.
  An element of a list of lists that is the argument itself, as in
  `xss.count(xss[0])`, is equal to it with no element compared (#1397).
  Iteration requires copyable elements at instantiation (#194, #1178).
- `__getitem__(i)` with one argument is the subscript `xs[i]`, which the
  compiler's subscript calls: inference makes it that subscript
  (`MojoGrimoire.Parse.listSubscript`), so it is checked, located and run
  as `xs[i]` is, a constant negative index and a `ref` or `mut` use
  included. With any other number of arguments, or an index that is no
  `Int`, it is `noMatchingMethod`, since the getter has several
  overloads. A member, a subscript or a transfer of its result, and its
  use as the target of an assignment, are not read yet: the parser
  takes it as a value that is no place (#206). A `ref` bound to it on a
  transferred receiver, `xs^.__getitem__(i)`, may not be changed through
  (`immutablePlace`), as the compiler does (#931).
- A method with one signature reports a wrong number of arguments as
  `arityMismatch` ("invalid call to 'clear': unexpected argument") and an
  argument of the wrong type as `typeMismatch`; a method that takes its
  list `mut` on a list that may not change is `immutablePlace` ("invalid
  use of mutating method on rvalue"). As for the other calls, a wrong
  number of arguments comes first, then a list that may not change, then
  an argument of the wrong type, and only then a receiver or an argument
  that is not initialized.

- `swap_elements(i, j)`, `shrink(n)`, `resize(n, value)`,
  `unsafe_get(i)` and `unsafe_set(i, value)` (#910). In range they follow
  the pin. `swap_elements` takes its list `mut` and two `read` `Int`s,
  swaps the two elements, and gives `None`; `swap_elements(i, i)` keeps
  the list. `shrink` takes its list `mut` and an `Int`, keeps the first
  `n` elements and destroys the others, the first first, before the call
  returns; a length beyond the list's aborts at every level ("You are
  calling List.shrink with a new_size bigger than the current size"), a
  run-time failure. `resize` takes its list `mut`, an `Int` and an
  element `read`, which it copies: to a shorter length it destroys the
  elements past it, the first first, and to a longer one it appends
  copies of the element; a transfer `e^` passed as the element borrows
  `e`, and an element that the argument makes, such as `S(9)`, is
  destroyed once the call is done, after the elements. Its element is
  the standard library's `fill: T`, of the generic element type, which
  Mojo passes by reference even for an `Int`, a `Bool` or a
  register-passable struct: so an element of the list itself, or a `ref`
  to one, passed to it aliases the list, `argumentExclusivity`
  ("aliasing values passed mutably to 'self' argument and passed
  immutably to 'fill' argument"), where `xs[0] + 0` or a copy in a
  variable does not (`MojoGrimoire.Check.genericLocs`). Its growth is
  bounded by fuel, as when building a list from a range. It has several overloads, so a wrong number of arguments, `resize(5)`
  included, an argument of the wrong type, a list that may not change, and
  elements that cannot be copied (`Movable` alone) are `noMatchingMethod`;
  its keyword form, `resize(unsafe_uninit_length=n)`, is outside the
  subset (#1740). `unsafe_get` takes its list `read`
  and an `Int`, and gives a reference to the element: inference makes it
  the subscript `xs[i]`, as for `__getitem__`, so a `ref` bound to it, a
  `mut` argument and an implicit copy behave as they do for `xs[i]`. An
  index written as a literal of one `Int`, `[e]`, which Mojo makes the
  `Int` `e` and the subscript would reject (`noMatchingMethod`), is read
  as `e`, as the pin does, `[[e]]` too. A constant below zero still names an
  element for `unsafe_get` (#998). The ordinary subscript and
  `__getitem__` reject it as `negativeIndex`. For `unsafe_get`, inference
  defers its bounds check with `runtimeIndex` after wrapping the constant
  to the width of `Int`. A `ref` binding or a call passing the element
  `mut` is then valid on a mutable list, and an implicit copy of an
  element that is only `Copyable` still fails as `implicitCopy`. The
  checked build fails at run time even for an unused `ref` binding.
  `unsafe_set` takes its list `mut`, an `Int` and an element `var`, puts
  the element at the index and destroys the one it replaces before the
  call returns. The methods of one signature report a misfit as the
  others do, below.

  Out of range, the compiler's default build checks none of them but
  `shrink` beyond the length: `swap_elements(0, -1)` prints what memory
  holds, `shrink(-1)` and `resize(-1, 0)` leave a length of -1, and
  `unsafe_get` and `unsafe_set` read and write past the list. The human
  ruled on 2026-12-10 (#910) that the model fails at run time wherever an
  index or a length is out of range, as a checked build (`-D ASSERT=all`)
  does for `swap_elements` ("The indices provided to swap_elements must
  be within the range [0, len(List))"); `indexOutOfBounds`, as for the
  other methods. Those programs stay out of the suite, which cannot
  compare undefined behaviour. Rejected: exit 3 when a run reaches such a
  call, which has no precedent, and leaving the five methods
  `unknownAttribute`.

- An explicit `xs.__init__(…)` does not initialize `xs` (#1222). It
  builds a new list, as `List[T](…)` does with the same argument, gives it
  back and leaves `xs` as it is. So a receiver with no subscript or
  transfer is not used: it may be uninitialized, moved or destroyed, and
  its mention does not keep it alive. A receiver that is transferred or
  holds a subscript is evaluated before the argument, and is not consumed.
  An argument that fits no initializer is `noMatchingMethod`; a `range`
  call that fits no form of `range` stays `noMatchingInit`
  (`MojoGrimoire.Check.checkListSource`).
- An explicit `xs^.__deinit__()` consumes `xs` and destroys its elements,
  the first first, before the call returns. The variable or field may be
  assigned again. `xs.__deinit__()` is `implicitCopy`, since the call
  would copy the list, and an argument is `arityMismatch`.
- Neither name is a field, so `xs.__init__ = 1` and `xs.__deinit__ = 1`
  are `immutablePlace`. A bare `xs.__init__` or `xs.__deinit__` with no
  call is outside the subset (#935).
- `byte_length()` takes its list `read` and gives an `Int` (#1218): the
  length times the size of an element, wrapped as `Int` arithmetic is.
  Capacity does not count. The layouts are those of
  [Byte layout](semantics-interpreter.md#byte-layout). A run-time list
  holds no element type, so inference names the call with the size,
  `byte_length$8` for a `List[Int]` (`MojoGrimoire.Check.sizedMethodName`),
  as it does for an array's `concat`. A use without a call, such as
  `var f = xs.byte_length`, is a bound method, which stays outside the
  subset (#935), and so does a call on a list whose element type has no
  layout, such as `None` or a string; the model rejects or excludes each
  such list today. Rejected: `unknownAttribute` for a use without a call,
  which the pin does not report. `ref r = xs.byte_length()` is
  `notAReference`, as for `len(xs)`, where the pin reports
  `escapingReference` (#124).

## Allocated capacity

`capacity()` reads the number of allocated element slots as an `Int`.
`reserve(n)` takes the list `mut`, an `Int` by `read`, and returns
`None`. It raises capacity to exactly `n` if larger, and leaves the
contents and length alone. A negative request does nothing. The
mutation invalidates existing references to elements even if storage
does not grow. Both methods have the bare-name diagnostics of
`index` (#935). A `ref` binding to either result is `escapingReference`
once the call fits. Assignment through a call remains #1010.

The pin at both optimization levels gives a literal, a construction
from an iterable and a strided slice as many slots as elements.
`xs.copy()` and a transfer preserve capacity, even for an empty list.
`List[Int](xs)` and `xs.__init__(xs)` instead allocate for the length.
`append`, `insert`, `extend` and `resize` keep storage if the result
fits. Otherwise they take the larger of twice the old capacity and
the required length. This grows zero to one on the first append.
`pop`, `clear` and `shrink` keep storage, as do changes to individual
elements. Spare slots contribute nothing to equality, printing,
destruction or `byte_length()`. The model stores a count, so reserving
space allocates no placeholder elements. See the recordings under
`tests/conformance/list_capacity/` (#909).

## Finding the first index

`index(value, start, stop)` (#1212) borrows both the list and the
value. It requires equality and accepts a movable-only element. The
first matching index is absolute. The default interval covers the
whole list. Negative bounds count from the end, both bounds are
clamped and the stop is exclusive. An explicit `None` also selects the
default stop. A miss raises `ValueError: Given element is not in list`.
Resolve argument and equality errors before the raising context (#974).
A stop expression of type `None` is evaluated. Places are read after
the bounds are evaluated. A temporary search value dies before the
handler runs, including when a bound itself raises. A reference bound
to the result owns a fresh mutable integer, just as a local declared
with that value does. This covers the specific result of `index`.
The general rule for temporary reference targets belongs to #124.

A bare `index` gives `unsupportedBoundMethod` (#935), a printed one
`typeMismatch` (#197) and an assignment `immutablePlace`. See the pin
recordings in `tests/conformance/list_index/`.

## Iterators

`__iter__()` and `__reversed__()` take no arguments. A surplus argument
gives `noMatchingMethod` for the overloaded forward method and
`arityMismatch` for the reverse one. The borrowed forward iterator needs
a copyable element at instantiation (#1178). The reverse method checks
the constraint on the call itself. Both report `violatedConstraint`.
The consuming forward iterator works with movable-only elements.
See [list loops](semantics-loop-exits.md#list-loops) for lifetimes.

The methods follow `index` for bare, printed and assigned names (#935).
Printing the iterator itself is `notPrintable`. The public iterator type
parameters remain outside the subset (#977).

## Private storage

On the December 13 pin (#1223), `_len` is an `Int` place. A write through
it or an alias keeps the given prefix and the capacity. It neither
initializes elements nor destroys them. Mutating `_realloc` moves the
elements into the exact capacity requested, including a smaller one
that still fits. The method `_grow_amortized` uses the growth rule above.
The method `_unchecked_grow` uses the same rule and copies its generic
`read` fill once per new slot. Matching the arguments precedes the
`Copyable` constraint. Passing a list element as fill aliases `mut self`.

The four `_annotate_*` methods read the list. Their arguments have
effects, but the annotations change no list value. The consuming
`_unsafe_assume_destroyed_and_deallocate` releases storage without
running destructors. These eight methods have the same closure
diagnostics as `reserve` (#935).

The human ruled on 2026-12-15 that invalid storage operations fail at
run time. Use `indexOutOfBounds` for negative requests, exposing slots
outside the initialized prefix, reallocating below length, growing to a
shorter length or discarding live elements requiring destruction.
Keep those probes compile-only on the pin. The Lean checks exercise
the failures. Defined cases are in `tests/conformance/list_storage/`.

## Outside the subset

The human ruled on 2026-12-10 (#911) that a use of a member of `List`
whose types the model does not have yet is outside the subset (exit 3),
until each type's own issue models it, so that the model makes no class
claim where the compiler accepts the program; those programs stay out of
the suite. Rejected: reporting them `unknownAttribute` until each type
arrives. The members are `try_index` (an
`Optional`), `__hash__`,
`write_to`, `write_repr_to`, `unsafe_ptr`,
`unsafe_take_allocation`, `deinit_with` (a closure), and the private
methods, fields and parameters that Mojo does not hide: `_storage`,
`_storage_ptr`, `_unsafe_next_uninit_ptr`, `_dangling_storage`,
`_dealloc_storage`, `_write_self_to`, `_PointerType` and `_InteriorOrigin`
(`MojoGrimoire.Parse.unmodelledListMembers`), each probed on the pin. A
use is a call, a read, an assignment or a method named without a call,
on a receiver that inference types as a list
(`MojoGrimoire.Parse.typedOutsideSubset`). A name that `List` lacks, such
as `xs.appendd(1)` or `xs._foo`, stays `unknownAttribute`, as the pin
reports it. A slice is on [semantics-slices.md](semantics-slices.md). A
keyword argument binds to the names of these methods' parameters
([semantics-keyword-arguments.md](semantics-keyword-arguments.md)). What remains of each type is #975.

The public compile-time members `T`, `IteratorType`, `IteratorOwnedType`,
`__unsafe_is_trivially_copyable`, `__unsafe_is_trivially_movable` and `__unsafe_is_trivially_deinitable`
are also [outside the subset](semantics-subset.md#outside-the-subset)
(#977). All six exist even when the elements cannot be copied.

## Not yet modelled

The compiler's other methods on a list stay `unknownAttribute`, where the
compiler accepts them, until the sub-issues of #427 cover them:

- `__add__`, `__iadd__`, `__mul__` and `__imul__` by name (#908), with the
  operators `+`, `+=`, `*` and `*=` of #188.
- `xs.__getitem__(i)` and `xs.unsafe_get(i)` as an assigned place, changed in place, transferred
  or before a field or a method (#913, #206). The methods of an `Array`
  are on [semantics-array-methods.md](semantics-array-methods.md).

## Fields of the type `List`

`List.a`, where the program declares nothing named `List`, is a field of the
prelude's type (#1039). The model reports the pin's error for two forms only:

- a name `a` that `List` lacks, in any position, is `unknownAttribute`;
- a member `a` that `=`, `+=`, `-=` or `*=` follows is `immutablePlace`.

The parser reads `List.a` as a name in these two forms alone, and keeps the
syntax error for every other, so that no construct joins the excluded list
without the human. A pass (`markPreludeFields`) renames the root to
`&List.a`, which no program can write, and the checker's lookup decodes it,
so that the error comes in the order of a lookup of `List`.

Which members of `List` are read or called is #1036's question. `List[Int].x`,
`List = 1`, `print(List)` and the attributes with no class are #1246.
The lists of attributes are in `Check/PreludeAttributes.lean`; probe them
again when the pin moves.
