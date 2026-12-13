# Current decisions: semantics, returns

This page continues [semantics.md](semantics.md#the-static-checker) with
what a return does, the state a function must leave at a return, and the
receiver of a method that declares its `self` `out`. Where the two
disagree, the model follows the compiler.

- `return x` moves a variable the function owns. Any other returned place
  is copied implicitly, so it must be implicitly copyable. In an `__init__`,
  `return e` initializes `self` with `e` of the struct's own type: the old
  `self`, when it holds a value, is destroyed first, and a place among `e`
  is copied (or transferred with `^`), not moved implicitly. When the
  returned expression reads `self`, it is evaluated before the old `self`
  is destroyed, so it sees the value `self` held.
- At every return, explicit or implicit, a `mut` parameter and the `self`
  of `__init__` must be wholly initialized. Otherwise the program is
  rejected as `uninitializedAtExit`, the class of the compiler's "is
  uninitialized at (the implicit) return from this function" (#52).
- A method that is not `__init__` and declares its `self` `out` has, in
  its body, a `self` of type `None`, as the compiler types it: a field or
  a method of it is `unknownAttribute`, named with the type's name, an
  assignment to it is `typeMismatch`, and a body that never touches it
  leaves it uninitialized, which is `uninitializedUse`. A body that
  writes a field of it therefore reports that field, not the
  declaration, and a `__copyinit__` or `__moveinit__` that returns a
  value reports its body first, as the pin does (#447). Such a method
  returns nothing, otherwise it is `invalidReturn`, and takes no later
  `out` parameter, which is `invalidConvention`: a method has one `out`
  parameter at most, its receiver or its result. A method other than
  `__init__` may take a later `deinit` parameter of the struct's type; one
  of another type is `invalidSelf` (#1019, `rejected/copyinit_*`,
  `rejected/moveinit_*`).
