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
- Of `Dict` the method `take_items()` anywhere but in the header of a loop, and
  `fromkeys` from an iterator such as `d.keys()`
  ([#1825](https://github.com/pmatos/mojo-grimoire/issues/1825)).
- A dictionary with a hasher of its own, `Dict[K, V, DefaultHashBuilder[H]]`,
  and the hash of a `Deque`
  ([#2056](https://github.com/pmatos/mojo-grimoire/issues/2056)).
- A parameter of the type `Variant` without its arguments
  ([#2052](https://github.com/pmatos/mojo-grimoire/issues/2052)), and a
  variant that is a constant or a default value
  ([#1814](https://github.com/pmatos/mojo-grimoire/issues/1814)).
- The `element_type` of a static tuple
  ([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)), and `StaticTuple[T, n]()` for an element that is no
  number and no `Bool` ([#1822](https://github.com/pmatos/mojo-grimoire/issues/1822)).
- The method `copied` of an optional pointer
  ([#1822](https://github.com/pmatos/mojo-grimoire/issues/1822)).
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
- Of `std.algorithm` and `std.benchmark`, a call of
  `vectorize` whose `None` is kept or returned, and a type of functions that have brackets of
  their own, `def[w: Int](i: Int) -> None`
  ([#1814](https://github.com/pmatos/mojo-grimoire/issues/1814)); and
  `Bench.bench_function` of a closure that owns what it captured and takes no
  `Bencher`, and `Bencher.iter` in a function that cannot raise
  ([#2055](https://github.com/pmatos/mojo-grimoire/issues/2055)).
- Of a loop over a struct of the program with an iterator of its own: a
  `__next__` that raises another error than `StopIteration`, an `__iter__` whose result has no `__next__`,
  `List(r)` of such a struct, and a loop over a value whose type
  is a parameter that is `Iterable`
  ([#1825](https://github.com/pmatos/mojo-grimoire/issues/1825)).
