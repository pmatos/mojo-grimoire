# Current decisions: semantics, the methods of an array

This page continues [semantics-lists.md](semantics-lists.md#arrays) with
the methods of `Array[T, N]`, as
[semantics-list-methods.md](semantics-list-methods.md) does for a list.
The human ruled on 2026-12-10 that the ruling on the methods of a list
(#427) extends to an array: the model follows the compiler on every
method that it accepts on an array, as for a list (#912). Rejected:
marking them outside the subset (exit 3) for now.

## The members of an array at the pin

The members that the pin's `Array` accepts, found by probing each name
that `std/collections/array.mojo` and the traits it conforms to declare
as `_ = a.NAME`, are these; every other name, `__bool__`, `count`,
`clear`, `__setitem__` or `__add__` among them, is `unknownAttribute`, as
the compiler reports "value has no attribute".

- Modelled: `copy` and the six comparison methods
  ([semantics-lists.md](semantics-lists.md#arrays)), and `__len__`,
  `__getitem__`, `__contains__`, `unsafe_get` and `concat` (below).
- Outside the subset, exit 3, by the ruling of 2026-12-10 on #911, since
  they use types the model does not have yet: `__hash__` (a hasher),
  `write_to` and `write_repr_to` (a writer), `unsafe_ptr` (a pointer),
  `__iter__` and `__reversed__` (iterators), `get_type_name` (a string),
  `deinit_with` (a closure), `repeat` and `__getitem_param__` (a parameter
  of the call), `__init__` and `__deinit__` called by name, and the
  private methods and fields `_unchecked_get`, `_compare`,
  `_write_self_to`, `_to_device_type`, `_byte_size_favors_field_copy`,
  `_is_convertible_to_device_type`, `_is_implicitly_encodable_to`,
  `_array`, `_cabi_element_type`, `_cabi_length` and `_DeviceElementType`
  (`MojoGrimoire.Check.arrayOutsideMembers`). Only a member of a value
  that inference types as an array is excluded
  (`MojoGrimoire.Parse.typedOutsideSubset`): a struct's own `write_to` is
  checked as usual. The suite holds none of these programs; Lean tests
  pin their exit 3.
- The compile-time members that arrays share with lists are
  [outside the subset](semantics-subset.md#outside-the-subset) (#977).
  The remaining array members `length`, `type` and `device_type` still
  give `unknownAttribute` until #982 applies the same ruling to them.

## The methods modelled

- `__len__()` gives the array's size, an `Int`, and takes the array
  `read`, so a `read` parameter may call it.
- `__contains__(v)` takes the array and `v`, an element, `read`, and gives
  whether an element equals `v`, as a list's does
  ([semantics-list-methods.md](semantics-list-methods.md)): a transfer
  `p^` borrows `p`, and the elements must be ones the model compares,
  `Int`, `Bool`, and arrays and lists of those. For a struct element the
  compiler checks the element type's conformance to `Equatable`
  ("violated constraint" when it does not conform); the model keeps
  `unknownAttribute` until conformances come with #194, as for a list.
  So it does for elements that hold `None`, which the compiler rejects
  the same way (`MojoGrimoire.Check.holdsNone`).
- `__getitem__(i)` with one argument is the subscript `a[i]`, a reference
  to the element, so it may be bound with `ref`, changed through or passed
  `mut`, and on a `read` parameter it may not change (`immutablePlace`).
  Unlike the subscript, which calls `__getitem_param__` for an index that
  the compiler computes and rejects one out of range when it compiles the
  program (`constantIndexOutOfBounds`, `negativeIndex`), the call by name
  checks every index at run time: `a.__getitem__(3)` on an array of three
  and `a.__getitem__(-1)` fail then. Inference makes the call that
  subscript with a constant index standing as the one element of an `Int`
  literal, which the model reads only at run time
  (`MojoGrimoire.Parse.runtimeIndex`). Another number of arguments, or an
  index that is no `Int`, is `noMatchingMethod`, as the getter has
  several overloads.
- `unsafe_get(i)` has one signature: it takes the array `ref` and gives
  a reference to the element, as `__getitem__` does, but its index takes
  any `Indexer`, so a `Bool` or a list literal is `typeMismatch`, and a
  wrong number of arguments `arityMismatch`. The index has a generic
  type, so the compiler passes it by reference: on an array that may
  change, an index that is a location in the array, such as
  `a.unsafe_get(a[0])`, `a.unsafe_get(a.unsafe_get(0))`,
  `n[0].unsafe_get(n[1][0])` or a `ref` bound to an element, is
  `argumentExclusivity`, though `a.__getitem__(a[0])` and `a[a[0]]` are
  accepted. An index in another array, in another field of the same
  struct, or computed, such as `a[0] + 0`, is accepted, and so is any
  index on a `read` array or on a transferred one, `a^.unsafe_get(a[0])`,
  which the compiler borrows immutably. The model takes the index `read`
  and, among the locations the call passes, locates it as `ref` is but
  never as passed mutably (`MojoGrimoire.Check.methodArgLocs`).
  Inference names the call `unsafe_get$array`
  (`MojoGrimoire.Check.arrayGetName`), as it names `concat$j`: an array
  and a list are one value when the program runs, and a list's
  `unsafe_get` that stays a call gives a copy of the element, where an
  array's gives a reference. Its index is not checked in
  the default build. The human ruled on 2026-12-10 for a list's
  `unsafe_get` (#910) that out of range it fails at run time in the model,
  as a checked build (`-D ASSERT=all`) does, and in range it follows the
  pin; the model reads an array's `unsafe_get` the same way, as the
  ruling of #912 asks for the methods of an array. The checked build at
  the pin aborts with "index 5 is out of bounds" for an array of three, a
  constant index included. Those programs stay out of the suite.
- `concat(rhs)` takes the array and `rhs`, an array of the same element
  type and any size `j`, both `deinit`, and gives a new array of the
  elements of the first, then those of `rhs`, of size `N + j`. Both are
  consumed: a variable needs `^` (`implicitCopy` otherwise, as an array
  may not be copied implicitly), is uninitialized after the call, and
  `^` on a `read` parameter is `transferFromBorrowed`. Its elements move
  into the result, so each is destroyed once, with the result. A literal
  argument is an array, `[]` one of size 0; an argument of another
  element type, or no array, is `typeMismatch`, and the result's size is
  part of its type, so `var c: Array[Int, 4] = a^.concat([3])` on an array
  of two is `typeMismatch` too. Inference names the call with the size
  of its argument's type (`MojoGrimoire.Check.concatName`), which the
  signature reads (`MojoGrimoire.Check.arrayMethod`).

A method with one signature reports a wrong number of arguments as
`arityMismatch` and an argument of the wrong type as `typeMismatch`, in
the order of [semantics-list-methods.md](semantics-list-methods.md).

## Not yet modelled

- A call on a value that is no place, such as `[1, 2].__len__()`, or a
  member of the result of a call, such as `a.__getitem__(1).__len__()`
  or `a^.concat(b^).concat(c^)`, is a syntax error, as for a list
  (#206).
- `a.__getitem__(i)` as the target of an assignment, `a.__getitem__(1) = 9`,
  which the compiler accepts, is a syntax error too, as for a list (#913).
- Keyword arguments, such as `a.__contains__(value=2)`, are a syntax
  error, as everywhere in the model.
