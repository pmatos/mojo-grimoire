# Whole parts of the language

These parts of Mojo are missing from the specification. Most uses give
a syntax error. A name with the form of an ordinary call can instead
be unrecognized.

- Of `DType` the static methods, such as `mantissa_width`, and of `SIMD` vectors
  the functions of `std.math`, and the hash
  ([#1813](https://github.com/pmatos/mojo-grimoire/issues/1813)).
- A constant with parameters inside a function, and a bare `Tuple` as the type
  of an argument ([#2052](https://github.com/pmatos/mojo-grimoire/issues/2052)).
- Of `Dict` the
  methods `keep_if` and `fromkeys`, and `keys()`, `values()`, `items()` and
  `take_items()` anywhere but in the header of a loop
  ([#1770](https://github.com/pmatos/mojo-grimoire/issues/1770)).
- A dictionary with a hasher of its own, `Dict[K, V, DefaultHashBuilder[H]]`,
  and the hash of a `Deque`
  ([#2056](https://github.com/pmatos/mojo-grimoire/issues/2056)).
- Of `Variant` the methods `deinit_with` and `is_type_supported`, the
  constructors with `copy=`, `move=` and `init_with=`, the type without its
  arguments, and a constant or a default value that is one
  ([#2059](https://github.com/pmatos/mojo-grimoire/issues/2059)).
- Of an array the methods `repeat` and `deinit_with`, the constructors with
  `copy=` and `fill_with_unrolled=`, and a size that is left out, `_`. Of a
  static tuple or a list of indices a constant or a default value that is one,
  an assignment to a part of an element, `t[0].x = 1`, an `element_type`, and
  the hash. `StaticTuple[T, n]()` for an element that is no number and no `Bool`
  ([#2060](https://github.com/pmatos/mojo-grimoire/issues/2060)).
- Of a deque and a linked list the method `deinit_with`. A reference to an element of a linked list or
  of a heap stays usable after the collection has changed, which is an error in Mojo. `Counter(xs)` of an array.
  Of `BitSet` the method `test_range`, the constructor from a vector, `truncate_set_bits`, and
  a size below 0
  ([#2061](https://github.com/pmatos/mojo-grimoire/issues/2061)).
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
- A `match` of the running program on a type, a pattern `.c` for a member `c` of
  the subject's type that is no case, a list pattern on a number, and a struct
  pattern in an assignment or a `for` loop
  ([#1810](https://github.com/pmatos/mojo-grimoire/issues/1810)).
- Of files and input
  ([#1821](https://github.com/pmatos/mojo-grimoire/issues/1821)): the type
  `IOError` of the error that opening a file raises, the order of the names in
  a directory that holds more than one, the size of a directory, a file's
  times and owner, `std.sys.stdin`, writing bytes, and paths that lead out of
  the directory of the run.
- Overloaded operators and the other overloaded methods that the
  language calls by a construct of its own
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)).
- Type arguments in a call of a method, a member of `s[i, j]`, `s[i, j] op= v`
  with a call among the indices, and names in backticks with other characters than
  letters, digits and `_`
  ([#1740](https://github.com/pmatos/mojo-grimoire/issues/1740)).
- Of the parameters that take any number of arguments
  ([#1917](https://github.com/pmatos/mojo-grimoire/issues/1917)): a function
  with `*xs` or `**k` used as a value, all the arguments for `*xs: *Ts` given to a
  function as one value, and the private members of a `StringDict`.
- A conversion by an `@implicit` initializer with parameters of its own in brackets,
  `def __init__[T: Copyable](out self, x: T)`, and two methods of a generic struct
  that have the same parameters for one type, such as `f(self, x: Int)` and
  `f(self, x: Self.T)` in `Box[Int]`
  ([#1917](https://github.com/pmatos/mojo-grimoire/issues/1917)).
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
- Of values that must be destroyed by a call, `forget_deinit`. Such a value is
  lost, and the specification does not say so, where a function borrows it and then enters a
  loop without end that never reads it
  ([#2051](https://github.com/pmatos/mojo-grimoire/issues/2051)).
- Of `std.testing`, `discover_tests` of every function anywhere but in
  `main`, and `assert_raises` with a type or a value of an error
  ([#2053](https://github.com/pmatos/mojo-grimoire/issues/2053)); a call of
  `vectorize` that is not a line by itself or whose function is not a name
  ([#2054](https://github.com/pmatos/mojo-grimoire/issues/2054)); and
  `Bench.bench_function` of a closure that owns what it captured and takes no
  `Bencher`, and `Bencher.iter` in a function that cannot raise
  ([#2055](https://github.com/pmatos/mojo-grimoire/issues/2055)).
- Chained comparisons, such as `1 < 2 < 3`
  ([#1819](https://github.com/pmatos/mojo-grimoire/issues/1819)).
- Of a loop over a struct of the program with an iterator of its own: a
  `__next__` that returns a reference or raises another error than
  `StopIteration`, an `__iter__` whose result has no `__next__`, `enumerate`,
  `zip` and `List(r)` over such a struct, and a loop over a value whose type
  is a parameter that is `Iterable`
  ([#2047](https://github.com/pmatos/mojo-grimoire/issues/2047)).
