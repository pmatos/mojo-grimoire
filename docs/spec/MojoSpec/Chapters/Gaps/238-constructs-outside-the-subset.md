# Constructs outside the subset

The specification distinguishes a program outside the subset from a
rejected program. Some limits depend on the values reached during a run.

```
def main():
    var r = range(3)
    var b = r.bounds()      # how many elements are left
    var n = "a b".as_string_slice()   # a member of a literal not yet defined
```

- Of an iterator that a variable holds: one as an argument of a function whose
  parameter is an `Iterator` or an `Iterable`. When a value that an iterator
  owns is passed on to another iterator, a value it no longer needs may die earlier than in
  the compiler, and the tuple of a round of `enumerate` or `zip` may die after a variable
  that was copied out of it
  ([#1825](https://github.com/pmatos/mojo-grimoire/issues/1825)).
- An evaluated `len(r)` or `r.__len__()` for a range with more
  than `Int.MAX` elements remaining
  ([#239](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7764701447)).
  A length that fits after taking an element is available even when
  the initial count was larger.
- The type of a range as an argument of another type, as in
  `Optional[type_of(range(3))]`
  ([#1903](https://github.com/pmatos/mojo-grimoire/issues/1903)).
- A range of floating-point numbers whose number of elements no `Int`
  holds, once an element is asked for
  ([#1028](https://github.com/pmatos/mojo-grimoire/issues/1028)).
- The method `bounds` of a range, which gives a tuple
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
- Some members that the type of a number alone gives, such as
  `x.device_type` or `x.is_tuple`, a method named on a type that a variable
  or an argument keeps, as in `var f = Int.copy`, and `List` without the type
  of its elements before a member, as in `List.append`
  ([#1597](https://github.com/pmatos/mojo-grimoire/issues/1597)). An origin that a variable
  keeps, as in `var o = MutAnyOrigin`, is outside too
  ([#1822](https://github.com/pmatos/mojo-grimoire/issues/1822)).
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
- The private fields `s._ptr_or_data`, `s._len_or_data` and `s._capacity_or_data` of a `String`, which
  depend on where its bytes lie ([#1903](https://github.com/pmatos/mojo-grimoire/issues/1903)); one of the numbers of
  `String` named on a value that no variable holds, such as `f().INLINE_CAPACITY`
  ([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)). As a number in a type, as in
  `Array[Int, String.REF_COUNT_SIZE]`, it is rejected here, though valid
  ([#1814](https://github.com/pmatos/mojo-grimoire/issues/1814)).
- Padding, such as `s.ascii_rjust(5, "é")`, with a fill that starts
  with a byte past ASCII, however the fill is written. It would pad with
  that byte alone, giving text that is not UTF-8. When no padding is
  needed, the fill is unused
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
- A transfer out of a field or an element of a value that no variable
  holds, such as `f().x^`, and two transfers in a row, `f()^^`. The
  value itself is in the subset, `f()^`
  ([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)).
- Overloads of a method that a test, a conversion or a copy calls, such as
  `__bool__` or `copy`
  ([#1917](https://github.com/pmatos/mojo-grimoire/issues/1917)).
- A use of a member of `List` whose types the specification does not
  define yet, such as `xs.try_index(2)`,
  `xs.write_to(w)`, or a private member such as
  `xs._storage` or `xs._storage_ptr()`
  ([#975](https://github.com/pmatos/mojo-grimoire/issues/975)). So is a keyword
  argument whose parameter the specification does not name, or one with an
  effect out of the order of the parameters
  ([#1740](https://github.com/pmatos/mojo-grimoire/issues/1740)).
- A call of the method `byte_length` on a list whose element type
  has no known layout. In particular `List[String]` has a known
  layout of 24 bytes per element
  ([#1218](https://github.com/pmatos/mojo-grimoire/issues/1218)).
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
