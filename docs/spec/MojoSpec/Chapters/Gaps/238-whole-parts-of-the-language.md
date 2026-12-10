# Whole parts of the language

These parts of Mojo have no syntax in the specification at all. A program
that uses one is a syntax error here.

- Numeric types other than `Int` and `Bool`: `Float64` and the other
  floating-point types, `UInt` and the sized integers, and `SIMD` vectors.
- The operators `/`, `**`, `&`, `|`, `^`, `~`, `<<`, `>>`, `is` and `in`.
- Strings as values: the type `String`, string literals anywhere but as
  arguments of `print`, and string methods
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238),
  [#243](https://github.com/pmatos/mojo-grimoire/issues/243)).
- Tuples, `Optional`, `Dict`, `Set`, `Span`, pointers and the rest of the
  standard library's types
  ([#445](https://github.com/pmatos/mojo-grimoire/issues/445)); the
  methods of `List` the specification lacks are listed under the
  constructs it rejects.
- `for` loops, `break` and `continue`
  ([#276](https://github.com/pmatos/mojo-grimoire/issues/276)), and the
  statements `with`, `match`, `del` and `assert`.
- Errors: `raises`, `raise`, `try`, `except` and `finally`.
- Traits as declarations, parametric functions and structs (`[T: Trait]`),
  compile-time parameters, `comptime` and `@parameter`. A struct's
  conformances are read for its copying mode and for a name that is not
  a trait of the prelude; an empty list `()` and a composition `A & B`
  are syntax errors here
  ([#862](https://github.com/pmatos/mojo-grimoire/issues/862)).
- Functions as values, closures and nested functions
  ([#418](https://github.com/pmatos/mojo-grimoire/issues/418)), and
  overloaded initializers, operators and the other methods that the
  language calls by a construct of its own
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)).
- Keyword arguments and default values of parameters
  ([#352](https://github.com/pmatos/mojo-grimoire/issues/352)), and
  variadic parameters.
- Modules and packages: `import` and `from … import`.
- A `;` that starts a line after a simple statement, which the compiler
  takes as the end of that statement, as in `print(1)` followed by a line
  `; print(2)`
  ([#906](https://github.com/pmatos/mojo-grimoire/issues/906)).
- A struct's body on the line of its `:`, as in `struct S: pass`
  ([#925](https://github.com/pmatos/mojo-grimoire/issues/925)).
