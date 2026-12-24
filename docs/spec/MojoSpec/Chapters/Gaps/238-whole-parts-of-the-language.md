# Whole parts of the language

These parts of Mojo are missing from the specification. Most uses give
a syntax error. A name with the form of an ordinary call can instead
be unrecognized.

- `DType` as a value of the running program, and of `SIMD` vectors the types
  whose element type is a parameter or is inferred, the functions of
  `std.math`, and the hash ([#1813](https://github.com/pmatos/mojo-grimoire/issues/1813)).
- Of `Dict` the
  methods `keep_if` and `fromkeys`, and `keys()`, `values()`, `items()` and
  `take_items()` anywhere but in the header of a loop
  ([#1770](https://github.com/pmatos/mojo-grimoire/issues/1770)).
- The methods `reverse` and `concat` of a tuple
  ([#1332](https://github.com/pmatos/mojo-grimoire/issues/1332)).
- The methods `map` and `copied` of an optional value, and a `for` loop
  over one ([#1332](https://github.com/pmatos/mojo-grimoire/issues/1332)).
- The rest of the standard library's types
  ([#445](https://github.com/pmatos/mojo-grimoire/issues/445)); the
  methods of `List` the specification lacks are listed under the
  constructs it rejects.
- A target of a `for` loop that is no name, such as `xs[0]`
  ([#1379](https://github.com/pmatos/mojo-grimoire/issues/1379)).
- An `else` block after a `for` or `while` loop
  ([#1376](https://github.com/pmatos/mojo-grimoire/issues/1376)).
- The statement `assert`.
- Some forms of `with`
  ([#1821](https://github.com/pmatos/mojo-grimoire/issues/1821)): an
  `__exit__` for errors that is generic or takes an error of the program's
  own type in a function declared `raises T`, a static `__enter__` or
  `__exit__`, and a type where the body starts, as in `with M as x: Int:`.
- An `enum` or a `union` with parameters, `comptime match`, and a list
  pattern or a struct pattern in an assignment or a `for` loop
  ([#1810](https://github.com/pmatos/mojo-grimoire/issues/1810)).
- Of files and input
  ([#1821](https://github.com/pmatos/mojo-grimoire/issues/1821)): the type
  `IOError` of the error that opening a file raises, the order of the names in
  a directory that holds more than one, the size of a directory, a file's
  times and owner, `std.sys.stdin`, writing bytes, and paths that lead out of
  the directory of the run.
- Closures, nested functions and function types that are not `thin`
  ([#937](https://github.com/pmatos/mojo-grimoire/issues/937)), and
  overloaded operators and the other overloaded methods that the
  language calls by a construct of its own
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)).
- Type arguments in a call of a method, a member of `s[i, j]`, `s[i, j] op= v`
  with a call among the indices, and names in backticks with other characters than
  letters, digits and `_`
  ([#1740](https://github.com/pmatos/mojo-grimoire/issues/1740)), and
  variadic parameters.
- A default value of a second index, as in `s[1]` for
  `def __getitem__(self, i: Int, j: Int = 7)`, and the use as a value of a
  function with a default value that is no literal
  ([#1689](https://github.com/pmatos/mojo-grimoire/issues/1689)).
- An `import` from the standard library of a name that the specification
  does not define, such as `from std.os import getenv`
  ([#1906](https://github.com/pmatos/mojo-grimoire/issues/1906)).
- Of values that must be destroyed by a call, a condition on `Deinitable` in a
  struct's list of traits, and `forget_deinit`. Such a value is lost, and the
  specification does not say so, where a function borrows it and then enters a
  loop without end that never reads it, and in a default method of a trait when
  the program has compile-time code
  ([#2051](https://github.com/pmatos/mojo-grimoire/issues/2051)).
- Chained comparisons, such as `1 < 2 < 3`
  ([#1819](https://github.com/pmatos/mojo-grimoire/issues/1819)).
