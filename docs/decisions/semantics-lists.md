# Current decisions: semantics, lists and arrays

This page continues [semantics.md](semantics.md) with the choices for
lists and arrays. An index of an `Int`, which reads its one element, is
on [semantics-int-index.md](semantics-int-index.md). Slices are on
[semantics-slices.md](semantics-slices.md).

## Lists

Lists, `List[T]`, follow the rules of
[the static checker](semantics.md#the-static-checker), with these choices
(#17):

- An element is part of its list for initialization: it is initialized
  whenever the list is, and cannot be transferred out (`xs[i]^`).
- Two places that go through elements of the same list overlap for
  argument exclusivity, whatever their indices.
- A list is copied only explicitly, with `.copy()`, and only when its
  elements can be copied. A list or an array whose element type cannot be
  copied reports `violatedConstraint`: the compiler finds `copy`, whose
  constraint on the element type fails, as the note says, "expected
  'conforms_to(T, Copyable)'", whatever the elements and at any depth of
  lists and arrays (#428). The check comes where the compiler resolves
  `copy`, after the place is typed and before the receiver or an index is
  read. A struct that cannot be copied has no `copy`, `notCopyable`
  (#410). `copy` takes no argument: `xs.copy(e)` is
  `arityMismatch` once `e` is typed, as the compiler reports "unexpected
  argument", whatever the elements, and so it is on an array, an `Int`, a
  `Bool` and a struct that can be copied.
- The methods of a list, and the built-in `len`, are on
  [semantics-list-methods.md](semantics-list-methods.md), and how their
  elements copy, move and die is on
  [semantics-list-elements.md](semantics-list-elements.md).
- `List[T]()` is an empty list. `List[T](e1, …, en)` with arguments is
  rejected (`noMatchingInit`), as the compiler rejects it, but for one
  list or array argument (see below) (#46). The only
  initializer of `List` at the pin that takes the elements as arguments
  (`std/collections/list.mojo:463`) also needs the keyword argument
  `__list_literal__`, which only a list literal passes: since Mojo 25.4, a
  literal `[e1, …, en]` calls `T(e1, …, en, __list_literal__: ())` for the
  type `T` expected where it stands, or `List` by default
  (`docs/site/releases/v0.25.4.md:117`). The same call explains why a
  literal that does not fit the list or array it initializes is
  `noMatchingInit` too.
- `List[T](e)` with one argument that is a list or an array of `T` is a
  new list of copies of its elements, in order, as the compiler builds it
  through the initializer of `List` from any iterable
  (`std/collections/list.mojo:485`). The human ruled on 2026-11-18 that
  the model follows the compiler here (#103). The argument may be a
  literal, a variable, a place such as an element, or a call's result. A
  literal there has no type expected, so it is an array, and `[[1], [2]]`
  is an array of arrays, which fits no `List[Int]`. Places in a nested
  literal are read once all the enclosing literal's elements have been
  evaluated (#759). In `List[Array[Int, 1]]([[w[0]], bump(w)])`, a call
  `bump` that changes the list `w` invalidates the first element's
  reference. In `[[w[0] + 1], bump(w)]` the addition has already read
  `w[0]`, so its result is kept. A direct transfer waits until the
  nested literal is built. With `a = [1]`, `[[a[0]], a^]` works, but
  `[[a[0]], take(a^)]` is `uninitializedUse` when `take` consumes `a`.
  The initializer takes
  the argument by `ref`: a place must be initialized, and is borrowed, so
  `^` on it has no effect, and `xs^` needs a value that could be
  transferred, as `xs^.f` does. A mutable place passed so may be changed,
  which invalidates a reference into one of its elements; through `xs^`,
  or from a `read` parameter, it is not. The new list is built in the
  place it is assigned to, so `xss[0] = List[Int](pick(xss, ys))`, with
  `pick` returning a mutable reference into `xss` or `ys`, is
  `argumentExclusivity`, as for any call that builds its result in place.
  A temporary argument is destroyed
  once its elements are copied, and a variable whose last use is the
  argument dies once the new list is built.
- `T` must be the source's element type, and must be copyable,
  explicitly or implicitly. A literal argument whose elements differ in
  type, also inside a nested literal, fits no initializer, since the
  compiler infers the literal's type while it looks for one. If `g()`
  returns nothing, `[g()]` has type `Array[None, 1]` (#131). The source
  element type differs from `Int`, so `List[Int]([g()])` gives
  `noMatchingInit`, as does `List[List[Int]]([[g()]])` (#141). Any other
  argument in the subset, an empty literal among them, fits no
  initializer either (`noMatchingInit`); a string literal is outside the
  subset (#180). The compiler reports a
  `List[T]` source whose elements cannot be copied as "cannot construct
  'List[T]' with itself", which the suite also maps to `noMatchingInit`
  ([conformance-classes-init.md](conformance-classes-init.md#initializations-that-fit-no-initializer)).
- For `List[T](range(…))`, see [constructing a list from a range](semantics-list-ranges.md).
- The constructors of `List` by keyword, such as `List[T](capacity=n)`, are
  on [semantics-list-elements.md](semantics-list-elements.md).
- `len` gives the length of a list or array, the
  [remaining length of a range](semantics-list-ranges.md#remaining-length)
  or 1 for an `Int`, a SIMD vector of width 1. `len` of a `Bool`, `None` or
  a struct without `Sized`, even one that declares `__len__`, or with a
  wrong number of arguments, is "no matching function in call to 'len'",
  which the suite maps to `noMatchingInit` (#190). The misfit comes after
  an error of typing in an argument and before any read. A string literal
  is outside the subset (#180). A `Sized` struct is still
  `noMatchingInit`, though the compiler accepts it (#230). A literal
  passed to `len` is an `Array[T, n]` of its first element's type `T`,
  to which the others are converted; a misfit, also inside one, is
  `noMatchingInit` before its copies, and an empty first element fits
  none (#341).

## Arrays

Arrays, `Array[T, N]`, hold exactly `N` elements inline. They follow the
rules of lists, with these differences, which the compiler at the pin
shows. The human ruled on 2026-11-16 that the model follows the compiler
here (#27).

- A literal `[e1, …, en]` is an `Array[T, n]`, with `T` the type of `e1`,
  unless a list is expected where it stands. A list is expected by the
  declared type of a variable, the type of a place assigned to, a
  function's result, a parameter, and the element type of an enclosing
  literal or of the list that `append` adds to, and by a list on the left
  of `==` or `!=`. A literal with no type expected and no elements,
  `var xs = []`, has no first element to give it a type. The suite maps
  the compiler's "cannot emit an empty list without a contextual type",
  matched whole, to `invalidType` (#128). A literal that is empty or
  holds an empty literal, passed where no list, array or `Int` is expected,
  does not fit: `typeMismatch` for a parameter, `noMatchingInit` for an
  initializer (#341).
- The first element of a bare literal, including one passed to `len`,
  follows the same late-read rule as the rest. A returned reference keeps
  every declared origin until the literal reads it. In
  `[sel(xs[0], y), grow(xs)]`, if both arguments are origins, appending
  to `xs` in `grow` invalidates the reference even if `sel` picks `y`
  (#140). A subscript read late still needs its getter's arguments (#191).
- In `print([1, True])` the elements do not agree on a type. The human
  ruled on 2026-12-01 (#197) that the suite maps "invalid call to 'print':
  could not infer type of parameter pack 'values' given value with
  unresolved type", matched whole, to `typeMismatch`. The words `print`
  and `values` are fixed in the message (#844). The same message covers
  `print([])`, `print([[]])`, `print([[], [1]])` and `print([[1], []])`
  (#1158). An element's own error comes first, even in a later argument.
  The first element gives the others a type when they fit it.
  `print([List[Int](), []])` prints `[[], []]`. In `print([1, []])`
  the empty literal must initialize an `Int` and fails the SIMD length
  constraint at instantiation (`noMatchingInit`). These rules also hold
  when the call supplies a value. In a converted literal, nested literals
  are built before their enclosing literal moves its elements. With
  `x: List[Int] = [1]`, `print([x^, [], [x[0]]])` prints `[[1], [], [1]]`
  and leaves `x` moved. This order concerns `print` (#758, #760).
- An array has `copy` and the six comparison methods
  `__lt__`, `__le__`, `__gt__`, `__ge__`, `__eq__` and `__ne__`, which are
  its operators called by name (#236,
  [semantics-comparisons.md](semantics-comparisons.md#the-comparison-methods-by-name)),
  and the methods of
  [semantics-array-methods.md](semantics-array-methods.md) (#912);
  two arrays compare
  ([semantics-comparisons.md](semantics-comparisons.md#comparisons-of-arrays-and-lists)).
  `len` and indexing work as on a list. At run time an array is a list
  value whose length is its size `N`.
- An array's size is part of its type, so `[1, 2, 3]` is not an
  `Array[Int, 2]`. The size in a type is an integer literal. A literal of
  another size, or with an element of another type, fits no initializer
  of the list or array it initializes (`noMatchingInit`): declared,
  assigned, returned, inside a literal of an expected type, or passed to
  a construction. Passed to a function or a method, the compiler converts
  it, and reports one that does not fit, even inside it, as a type
  mismatch, as the model does. So is an element of a literal with no
  expected type that differs from the first (#46).
- For a literal in a scalar context, see [conversion to `Int` and the
  order of errors in arithmetic](semantics-int-literals.md).
- A constant index into an array of `N` elements is rejected when it is `N`
  or more (`constantIndexOutOfBounds`); one known only at run time fails
  then, as on a list. A constant index into a list fails only at run time.
- A struct may not hold an array of itself: the compiler rejects it, and
  so does the model (`recursiveStruct`). A struct may hold a list of
  itself. The rule for cycles through several structs is in
  [semantics.md](semantics.md#the-static-checker).

- A struct may not lie on a cycle of fields with no field that holds the
  next struct through a list, such as a struct that holds itself directly
  or through arrays: the compiler rejects it, and so does the model
  (`recursiveStruct`). A cycle with a field through a list is accepted,
  through any number of structs and arrays, whatever its other fields,
  and whether or not its structs have a `__deinit__`, except where a
  `@fieldwise_init` struct's array field leads back to a struct that
  waits for it
  ([conformance-classes-structs.md](conformance-classes-structs.md#cycles-of-structs)).
  The nightly 1.3.0.dev2026111905 rejected some of these cycles, the
  compiler bugs D-0006 and D-0004, which the nightly 1.4.0.dev2026121305
  fixes.

Rejected: keeping every literal a `List`, which would accept programs that
the compiler rejects, such as `append` to an unannotated literal.

## How the interpreter stores the elements

The elements of a list or an array are a `MojoGrimoire.Interp.Storage`, a
tree of blocks of 32 elements (`BlockTree`). Reading or replacing an
element, adding or taking off the last one, taking off the first and
growing by copies of one value take a time that does not grow with the
length, up to the depth of the tree: five blocks for 33 million elements.
Its meaning is the sequence that `toList` gives: `toList_set`, `toList_push`
and the like say that each operation does to it what the operation of
`List` does, so none of this changes what a program does.

- A plain array was rejected. Lean changes one in place only while nothing
  else refers to it, and a step that changes a list holds it twice, in the
  store and in its hands, so that each write would copy the whole array:
  70 ms at 33 million elements, against 2 µs for the tree.
- Lean's own `PersistentArray` was rejected too: its functions are
  `partial`, so nothing can be proved about them.
- `resize` shares one block among all its copies, so a table of 16 million
  zeros takes no more memory than one of 32 until it is written.
- A list narrows each value that it takes in (`Stored.settle`) and counts
  its elements that lack a part (`Storage.holes`), so that passing a list,
  or a struct that holds one, to a function visits none of its elements.
