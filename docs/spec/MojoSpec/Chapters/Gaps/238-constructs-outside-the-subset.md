# Constructs outside the subset

The specification recognizes these constructs and marks a program that
holds one as outside the subset, without rejecting it.

```
def main():
    var r = range(3)        # a stored range
    var s = "hello"         # a string literal outside print
```

- A string literal used as a value anywhere but as an argument of
  `print`. Single and double quotes, ordinary and triple, all follow this
  rule. A docstring supplies no value
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
- A `for` loop over anything other than a call to the standard library’s
  `range` ([#1029](https://github.com/pmatos/mojo-grimoire/issues/1029)).
- A call of `range` outside a `for` header or the single argument of
  `List[T](…)` or `xs.__init__(…)` on a list
  ([#239](https://github.com/pmatos/mojo-grimoire/issues/239)).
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
  not define yet, such as `write_to`, `__iter__`, `__hash__`,
  `unsafe_ptr` or `get_type_name`, and the private members of an array,
  such as `_array`
  ([#911](https://github.com/pmatos/mojo-grimoire/issues/911),
  [#912](https://github.com/pmatos/mojo-grimoire/issues/912)).
- Overloads of `print`, `len` or `range`, of an initializer, or of a
  method that an operator, a subscript, a test, a call of a value or a
  copy calls
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)). Overloads
  of a free function, and of a method called by its name, are not
  outside the subset, and a call of one that two declarations fit
  equally well is rejected as ambiguous
  ([#761](https://github.com/pmatos/mojo-grimoire/issues/761)). Nor is one `__init__` of a `@fieldwise_init` struct
  beside the initializer it synthesizes: the `__init__` the program
  declares stands alone, so a construction that only the synthesized
  one fits is rejected, where the compiler runs it.
- A use of a member of `List` whose types the specification does not
  define yet, such as `xs.index(2)`, `xs.try_index(2)`, `xs.__iter__()`,
  `xs.write_to(w)`, `xs.unsafe_ptr()`, or a private member such as
  `xs._len` or `xs._realloc(10)`, and a bare `xs.__init__` or
  `xs.__deinit__` that is not called
  ([#975](https://github.com/pmatos/mojo-grimoire/issues/975)). A keyword argument is a syntax error
  ([#352](https://github.com/pmatos/mojo-grimoire/issues/352)).
- The method `byte_length` of a list used without a call, such as
  `var f = xs.byte_length`, which makes a method a value
  ([#935](https://github.com/pmatos/mojo-grimoire/issues/935)). A call,
  `xs.byte_length()`, is defined, except on a list whose element type
  has no layout, such as `List[String]`
  ([#1218](https://github.com/pmatos/mojo-grimoire/issues/1218)).
- A call of a function that declares `raises` in a function that does not,
  such as `print(boom(1))` in a `def main()`, which Mojo rejects as
  "cannot call function that may raise in a context that cannot raise",
  also when the call is one that an operator, a subscript, a test or a
  construction makes
  ([#974](https://github.com/pmatos/mojo-grimoire/issues/974)).
