## An `out` parameter outside the subset

An `out` parameter of a free function is the call's result. Two shapes of
it remain outside the subset, one reports a different class, and a result
built field by field is checked as the compiler checks it. A generic function with one, such as
`def pick[T: Copyable](out r: T): pass`, is a parametric function, which
the subset leaves out above: the compiler reads the declaration and
reports the unset result, and the specification reports a syntax error at
the declaration. A `main` that declares one, or any other shape of `main`
than no parameters and no result, is `noMain` in the specification, where
the compiler reports that `main()` does not return a value or does not
accept arguments ([#668](https://github.com/pmatos/mojo-grimoire/issues/668)).
A free function whose `out` parameter is named `self` is outside the
subset too: the compiler reads it as an `out` parameter named `self`,
accepts `def f(out self: Int): self = 1`, and reports `use of
uninitialized value 'self'` for one left unset, while the specification
reports `outside the subset` at the declaration. A result the body builds
field by field is rejected as the compiler rejects it: `'r'` used with all
fields manually initialized, without calling an `__init__` method, when
every field is assigned (`uninitializedUse`), and `'r.f'` uninitialized at
the return when a field is not (`uninitializedAtExit`).
