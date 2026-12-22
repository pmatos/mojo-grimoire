# Whole parts of the language

These parts of Mojo are missing from the specification. Most uses give
a syntax error. A name with the form of an ordinary call can instead
be unrecognized.

- `SIMD` vectors of more than one lane, `DType` as a value, and the
  functions on numbers, such as `min`, `abs` and `divmod`.
- The operator `is`.
- `Dict`, `Set` and the operators `in` and `not in`
  ([#1770](https://github.com/pmatos/mojo-grimoire/issues/1770)).
- Unpacking a tuple, as in `var a, b = t`, `a, b = t` and
  `for a, b in xs`, and the methods `reverse` and `concat` of a tuple
  ([#1332](https://github.com/pmatos/mojo-grimoire/issues/1332)).
- `Optional`, `Span`, pointers and the rest of the
  standard library's types
  ([#445](https://github.com/pmatos/mojo-grimoire/issues/445)); the
  methods of `List` the specification lacks are listed under the
  constructs it rejects.
- A target other than a single name in a `for` loop, including
  `ref i`, `(i)` and `xs[0]`
  ([#1379](https://github.com/pmatos/mojo-grimoire/issues/1379)).
- An `else` block after a `for` or `while` loop
  ([#1376](https://github.com/pmatos/mojo-grimoire/issues/1376)).
- The statements `with`, `match`, `del` and `assert`.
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
- Keyword arguments and default values of parameters
  ([#1740](https://github.com/pmatos/mojo-grimoire/issues/1740)), and
  variadic parameters.
- Modules and packages: `import` and `from … import`.
