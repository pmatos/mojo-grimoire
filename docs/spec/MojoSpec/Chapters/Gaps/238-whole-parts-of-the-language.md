# Whole parts of the language

These parts of Mojo are missing from the specification. Most uses give
a syntax error. A name with the form of an ordinary call can instead
be unrecognized.

- A parameter of the type of one literal, `b: type_of(3)`, and `call_location()` where
  no call of a function by its name stands, as in an operator or an initializer
  ([#1946](https://github.com/pmatos/mojo-grimoire/issues/1946)).
- A `SIMD` vector given to a hasher of the program where no brackets end in its
  number of lanes ([#2052](https://github.com/pmatos/mojo-grimoire/issues/2052)).
- A constant with parameters inside a function, and a bare `Tuple` as the type
  of an argument ([#2052](https://github.com/pmatos/mojo-grimoire/issues/2052)).
- Of `Dict` the methods `keys()`, `values()`, `items()` and
  `take_items()` anywhere but in the header of a loop, `fromkeys` from such an
  iterator, and `keep_if` with a function that has arguments in brackets
  ([#1770](https://github.com/pmatos/mojo-grimoire/issues/1770)).
- A dictionary with a hasher of its own, `Dict[K, V, DefaultHashBuilder[H]]`,
  and the hash of a `Deque`
  ([#2056](https://github.com/pmatos/mojo-grimoire/issues/2056)).
- A parameter of the type `Variant` without its arguments
  ([#2052](https://github.com/pmatos/mojo-grimoire/issues/2052)), and a
  variant that is a constant or a default value
  ([#1814](https://github.com/pmatos/mojo-grimoire/issues/1814)).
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
- A member `.c` with no type before it that is no case of an `enum`, in a default
  value or as an argument of a method, and a struct pattern in an assignment or a
  `for` loop
  ([#1810](https://github.com/pmatos/mojo-grimoire/issues/1810)).
- Of files and input
  ([#2048](https://github.com/pmatos/mojo-grimoire/issues/2048)): the order of
  the names in a directory that holds more than one, the size of a directory, a file's
  times and owner, bytes on an output that are not UTF-8, a program that ends because a
  write failed, and paths that lead out of the directory of the run to anything but
  `/dev/null` and `/dev/stdin`.
- Type arguments in a call of a method and a member of `s[i, j]`
  ([#1740](https://github.com/pmatos/mojo-grimoire/issues/1740)).
- Of the parameters that take any number of arguments
  ([#1917](https://github.com/pmatos/mojo-grimoire/issues/1917)): an overloaded function
  with `*xs` or `**k` used as a value, `*a: *Ts` in a function type, all the arguments for `*xs: *Ts` given to a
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
- The errors of a call of a function with parameters in brackets, where only a branch
  of a `comptime if` that is not chosen has the call: a `try` around it does not count them
  ([#1814](https://github.com/pmatos/mojo-grimoire/issues/1814)).
- The text of a library's error whose argument has an origin, such as that of an empty
  `Optional` of pointers
  ([#1946](https://github.com/pmatos/mojo-grimoire/issues/1946)).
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
- Of a loop over a struct of the program with an iterator of its own: a
  `__next__` that raises another error than `StopIteration`, an `__iter__` whose result has no `__next__`,
  `List(r)` of such a struct, and a loop over a value whose type
  is a parameter that is `Iterable`
  ([#1825](https://github.com/pmatos/mojo-grimoire/issues/1825)).
