# Whole parts of the language

These parts of Mojo have no syntax in the specification at all. A program
that uses one is a syntax error here.

- Numeric types other than `Int` and `Bool`: `Float64` and the other
  floating-point types, `UInt` and the sized integers, and `SIMD` vectors.
- The operators `/`, `**`, `&`, `|`, `^`, `<<`, `>>`, `is` and `in`.
- The type `String` and string methods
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
- Errors: `raise`, `try`, `except` and `finally`
  ([#974](https://github.com/pmatos/mojo-grimoire/issues/974)). A function
  may declare `raises`; a call of one in a function that does not is
  outside the subset.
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
