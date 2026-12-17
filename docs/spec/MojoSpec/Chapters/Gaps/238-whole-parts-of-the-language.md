# Whole parts of the language

These parts of Mojo are missing from the specification. Most uses give
a syntax error. A name with the form of an ordinary call can instead
be unrecognized.

- Numeric types other than `Int` and `Bool`: `Float64` and the other
  floating-point types, `UInt` and the sized integers, and `SIMD` vectors.
  For instance, `Int8(-128)` gives `unknownVariable` even as a range
  bound ([#1331](https://github.com/pmatos/mojo-grimoire/issues/1331)).
  This also affects `len(range(Int8(-128), Int8(127), 1))`, whose
  remaining count is 255.
- The operators `/`, `**`, `&`, `|`, `^`, `<<`, `>>`, `is` and `in`.
- The methods of `String` beyond those that the String chapter defines.
  A call such as `s.find(t)`, `s.strip()`, `s.replace(a, b)` or
  `s.join(xs)` gives `unknownAttribute`, and the repetition `s * 2` gives
  `typeMismatch`, where the compiler runs them
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238),
  [#243](https://github.com/pmatos/mojo-grimoire/issues/243)).
- Tuples, `Optional`, `Dict`, `Set`, `Span`, pointers and the rest of the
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
  ([#352](https://github.com/pmatos/mojo-grimoire/issues/352)), and
  variadic parameters.
- Modules and packages: `import` and `from … import`.
