# Whole parts of the language

These parts of Mojo are missing from the specification. Most uses give
a syntax error. A name with the form of an ordinary call can instead
be unrecognized.

- A parameter of the type of one literal, `b: type_of(3)`, and `call_location()` where
  no call of a function by its name stands, as in a sign, a subscript or a conversion;
  an operator with two operands has a place ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
- A `SIMD` vector given to a hasher of the program where no brackets end in its
  number of lanes ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
- Of `Dict` the method `take_items()` anywhere but in the header of a loop
  ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)), and
  `fromkeys` from an iterator or an optional value whose elements print when they are
  copied or moved ([#1594](https://github.com/pmatos/mojo-grimoire/issues/1594)).
- A dictionary with a hasher of its own, `Dict[K, V, DefaultHashBuilder[H]]`,
  and the hash of a `Deque`
  ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
- The `element_type` of a static tuple
  ([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)), and `StaticTuple[T, n]()` for an element that is no
  number and no `Bool` ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
- The method `copied` of an optional pointer
  ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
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
  ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
- The text of a library's error whose argument has an origin, such as that of an empty
  `Optional` of pointers
  ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
- An `import` from the standard library of a name that the specification
  does not define, such as `from std.os import getenv`
  ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
- Of values that must be destroyed by a call, `forget_deinit`. Such a value is
  lost, and the specification does not say so, where a function borrows it and then enters a
  loop without end that never reads it
  ([#2051](https://github.com/pmatos/mojo-grimoire/issues/2051)).
- Of `std.algorithm`, a call of
  `vectorize` whose `None` is kept or returned, and a type of functions that have brackets of
  their own, `def[w: Int](i: Int) -> None`
  ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
- Of a loop over a struct of the program with an iterator of its own: a
  `__next__` that raises another error than `StopIteration`
  ([#2047](https://github.com/pmatos/mojo-grimoire/issues/2047)).
- In generic code, a variable with the iterator over an `Optional[T]`, or with `enumerate` of a
  `List[T]`, where the bounds of `T` do not say that it can be copied
  ([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
