# Constructs outside the subset

The specification distinguishes a program outside the subset from a
rejected program. Some limits depend on the values reached during a run.

```
def main():
    var r = range(3)
    var it = reversed(r)    # a reversed iterator
    var n = "a b".as_string_slice()   # a member of a literal not yet defined
```

- A `for` loop over anything other than a range value
  ([#1029](https://github.com/pmatos/mojo-grimoire/issues/1029)),
  a list, an array, a view, a text, a dictionary, a set or a list iterator,
  such as an optional value
  ([#1214](https://github.com/pmatos/mojo-grimoire/issues/1214)).
- An evaluated `len(r)` or `r.__len__()` for a range with more
  than `Int.MAX` elements remaining
  ([#239](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7764701447)).
  A length that fits after taking an element is available even when
  the initial count was larger.
- A range of floating-point numbers whose number of elements no `Int`
  holds, once an element is asked for
  ([#1028](https://github.com/pmatos/mojo-grimoire/issues/1028)).
- A variable or parameter initialized with a range and annotated with
  the overloaded `range` ([#934](https://github.com/pmatos/mojo-grimoire/issues/934)).
  A range can be stored, copied, indexed, iterated or passed to
  `List[Int]`. Both `iter(r)` and `r.__iter__()` make a copy.
  Taking an element with `next(r)` or `r.__next__()` advances `r`.
  The fields of all three forms can be read, written or passed by reference.
  The distinct iterator returned by `reversed(r)` or `r.__reversed__()`
  and the constraints of the private count queries are tracked in
  [#1387](https://github.com/pmatos/mojo-grimoire/issues/1387).
  Other remaining uses include methods used as values and
  `bounds`, which gives a tuple
  ([#1332](https://github.com/pmatos/mojo-grimoire/issues/1332)).
- On a function of the program: a transfer `f^` or a subscript `f[…]` of
  its name ([#932](https://github.com/pmatos/mojo-grimoire/issues/932)), a
  field or a method of its name
  ([#933](https://github.com/pmatos/mojo-grimoire/issues/933)), and, as a
  value, an overloaded function, a function with a `ref` parameter or one
  that returns a reference
  ([#934](https://github.com/pmatos/mojo-grimoire/issues/934)).
- `List[T](…)` of a function type `T`, with arguments, whose elements Mojo
  gives a type that its compiler makes for them
  ([#969](https://github.com/pmatos/mojo-grimoire/issues/969)).
- A compile-time member of a value, including the type `xs.T` of the
  elements of a list or array, its iterator types and the flags for
  trivial copy, move and destruction. For example, Mojo prints `False`
  for `print(xs.__unsafe_is_trivially_deinitable)` on a list of integers
  ([#977](https://github.com/pmatos/mojo-grimoire/issues/977)).
- A member of an array that takes or gives a type the specification does
  not define yet, such as `write_to`, `__iter__`, `__hash__`
  or `get_type_name`, and the private members of an array,
  such as `_array`
  ([#911](https://github.com/pmatos/mojo-grimoire/issues/911),
  [#912](https://github.com/pmatos/mojo-grimoire/issues/912)).
- A call of a member of `String` that the specification does not define
  yet, such as `s.resize(8)`. A method named
  without a call is rejected. A name that
  `String` lacks, such as `s.nosuch()`, is `unknownAttribute`
  ([#243](https://github.com/pmatos/mojo-grimoire/issues/243)). The same
  holds for a member of a quoted literal, such as `"ab".as_string_slice()`; a name
  that the literal lacks, such as `"ab".replace(…)`, is `unknownAttribute`
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
- A t-string with a hole that a list, a tuple or an Optional holds, or that `raise`
  gives inside a `try`; an import of `TString`. Of an iterator over a text:
  `s.grapheme_indices()`, `nth`, `count` and `bounds`, and `next()` of one that gives views.
  Of the views of a text: a change or a copy of a list of them, a list literal of them
  followed by a use of their text, one in a tuple that is not taken apart at once, in a set or in a
  dictionary, the result of a generic function that gives one back, one as a value of a
  conditional expression, and one of bytes that are not UTF-8 or that change while it is in use.
  Of a pointer from `v.unsafe_ptr()` for such a view `v`: its address, and a comparison
  ([#1820](https://github.com/pmatos/mojo-grimoire/issues/1820)).
- A struct that `join` or `format` writes, by its own writer or, with
  `{!r}`, as its representation, such as `",".join([P(1)])` for a
  writable struct `P`
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
- Padding, such as `s.ascii_rjust(5, "é")`, with a fill that starts
  with a byte past ASCII, however the fill is written. It would pad with
  that byte alone, giving text that is not UTF-8. When no padding is
  needed, the fill is unused
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
- A subscript or a transfer of an operator's result, such as `(a + 2)[0]`
  or `(a + 2)^`. Its members can be read
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
- Overloads of `print`, `len` or `range`, or of a method that an operator,
  a subscript, a test, a call of a value or a copy calls
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)). Overloads
  of a free function, and of a method called by its name, are not
  outside the subset, and a call of one that two declarations fit
  equally well is rejected as ambiguous
  ([#761](https://github.com/pmatos/mojo-grimoire/issues/761)). Several
  initializers of a struct are also in the subset, the one from
  `@fieldwise_init` among them. Construction selects the better fit
  ([#1405](https://github.com/pmatos/mojo-grimoire/issues/1405)).
- A use of a member of `List` whose types the specification does not
  define yet, such as `xs.try_index(2)`,
  `xs.write_to(w)`, or a private member such as
  `xs._storage` or `xs._storage_ptr()`, and a bare `xs.__init__` or
  `xs.__deinit__` that is not called
  ([#975](https://github.com/pmatos/mojo-grimoire/issues/975)). So is a keyword
  argument whose parameter the specification does not name, or one with an
  effect out of the order of the parameters
  ([#1740](https://github.com/pmatos/mojo-grimoire/issues/1740)).
- The method `byte_length` of a list used without a call, such as
  `var f = xs.byte_length`, which makes a method a value
  ([#935](https://github.com/pmatos/mojo-grimoire/issues/935)). A call,
  `xs.byte_length()`, is defined, except on a list whose element type
  has no known layout. In particular `List[String]` has a known
  layout of 24 bytes per element
  ([#1218](https://github.com/pmatos/mojo-grimoire/issues/1218)).
- A use of a `Writer` parameter other than writing to it, `w.write(…)`,
  or passing it to a `write_to`, such as `w += s` or `len(w)`: the
  specification gives such a parameter the type `String`, the only
  `Writer` it has, whose other members `Writer` does not promise. A
  parameter of type `Some[K]` for a trait other than `Writer` is a
  syntax error
  ([#1333](https://github.com/pmatos/mojo-grimoire/issues/1333)).
- An evaluated operation on numbers whose result Mojo does not settle: a
  shift by a count below zero or at least the width of the type, `/` with a
  zero divisor, and, as the program runs, a division of the least value of a
  signed type by -1 at the widths that `IntDivision.settled` names. In code
  that never runs it has no effect
  ([#1331](https://github.com/pmatos/mojo-grimoire/issues/1331)).
- A method of a number called by its name, such as `x.__add__(1)` or
  `x.reduce_max()`
  ([#1114](https://github.com/pmatos/mojo-grimoire/issues/1114)), and a
  number made of several values, such as `Int8(1, 2)`
  ([#1331](https://github.com/pmatos/mojo-grimoire/issues/1331)).
