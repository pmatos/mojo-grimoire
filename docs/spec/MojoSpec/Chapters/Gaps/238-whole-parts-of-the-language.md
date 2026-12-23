# Whole parts of the language

These parts of Mojo are missing from the specification. Most uses give
a syntax error. A name with the form of an ordinary call can instead
be unrecognized.

- `SIMD` vectors of more than one lane, `DType` as a value, and the
  functions on numbers, such as `min`, `abs` and `divmod`.
- `Dict`, `Set` and the operators `in` and `not in`
  ([#1770](https://github.com/pmatos/mojo-grimoire/issues/1770)).
- The methods `reverse` and `concat` of a tuple
  ([#1332](https://github.com/pmatos/mojo-grimoire/issues/1332)).
- The methods `map` and `copied` of an optional value, and a `for` loop
  over one ([#1332](https://github.com/pmatos/mojo-grimoire/issues/1332)).
- `Span`, pointers and the rest of the
  standard library's types
  ([#445](https://github.com/pmatos/mojo-grimoire/issues/445)); the
  methods of `List` the specification lacks are listed under the
  constructs it rejects.
- A target of a `for` loop that is no name, such as `xs[0]`
  ([#1379](https://github.com/pmatos/mojo-grimoire/issues/1379)).
- An `else` block after a `for` or `while` loop
  ([#1376](https://github.com/pmatos/mojo-grimoire/issues/1376)).
- The statements `match`, `del` and `assert`.
- Some forms of `with`
  ([#1821](https://github.com/pmatos/mojo-grimoire/issues/1821)): an
  `__exit__` for errors that is generic or takes an error of the program's
  own type in a function declared `raises T`, a static `__enter__` or
  `__exit__`, and a type where the body starts, as in `with M as x: Int:`.
- Static methods, declared with `@staticmethod` and called as `S.m(…)`
  ([#781](https://github.com/pmatos/mojo-grimoire/issues/781)).
- Traits as declarations, parametric functions and structs (`[T: Trait]`),
  compile-time parameters, `comptime` and `@parameter`. A struct's
  conformances are read for its copying mode and for a name that is not
  a trait of the prelude.
- Closures, nested functions and function types that are not `thin`
  ([#937](https://github.com/pmatos/mojo-grimoire/issues/937)), and
  overloaded initializers, operators and the other methods that the
  language calls by a construct of its own
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)).
- Keyword arguments in square brackets, a member of `s[i, j]`, `s[i, j] op= v`
  with a call among the indices, and default values other than literals
  ([#1740](https://github.com/pmatos/mojo-grimoire/issues/1740)), and
  variadic parameters.
- Modules and packages. Of `import`, only the lines `from std.hash import …`
  and `from std.collections import …` for the names that the specification
  has, among the declarations of the file
  ([#1770](https://github.com/pmatos/mojo-grimoire/issues/1770)).
