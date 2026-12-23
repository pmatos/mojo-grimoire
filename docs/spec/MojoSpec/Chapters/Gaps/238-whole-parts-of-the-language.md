# Whole parts of the language

These parts of Mojo are missing from the specification. Most uses give
a syntax error. A name with the form of an ordinary call can instead
be unrecognized.

- `DType` as a value, and of `SIMD` vectors the types whose element type or
  number of lanes is inferred or computed, the functions of `std.math`, and
  the hash ([#1813](https://github.com/pmatos/mojo-grimoire/issues/1813)).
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
- The statements `match` and `assert`.
- Some forms of `with`
  ([#1821](https://github.com/pmatos/mojo-grimoire/issues/1821)): an
  `__exit__` for errors that is generic or takes an error of the program's
  own type in a function declared `raises T`, a static `__enter__` or
  `__exit__`, and a type where the body starts, as in `with M as x: Int:`.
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
- The library's own types of errors but `StopIteration`, such as
  `DictKeyError`, each of which is an `Error` here, a type of error in a
  function type, as in `def() raises E`, and a function that never returns,
  `-> Never` ([#1918](https://github.com/pmatos/mojo-grimoire/issues/1918)).
- An `import` from the standard library of a name that the specification
  does not define, such as `from std.os import getenv`
  ([#1906](https://github.com/pmatos/mojo-grimoire/issues/1906)).
- Chained comparisons, such as `1 < 2 < 3`
  ([#1819](https://github.com/pmatos/mojo-grimoire/issues/1819)).
- Of a loop over a struct of the program with an iterator of its own: a
  `__next__` that returns a reference or raises another error than
  `StopIteration`, an `__iter__` whose result has no `__next__`, `enumerate`,
  `zip` and `List(r)` over such a struct, and a loop over a value whose type
  is a parameter that is `Iterable`
  ([#2047](https://github.com/pmatos/mojo-grimoire/issues/2047)).
