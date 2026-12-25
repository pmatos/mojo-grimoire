# The examples of older issues

The programs that the issues #172, #239, #417, #781, #935, #1184, #1423 and
#1431 give, or describe, and that no other folder had: each was run on the
compiler before its issue was closed. The names say the subject:
`static_*` and `method_without_self` (static methods), `overload_*`,
`own_*` (several functions of the program named `len`, `print` or `range`),
`out_*` (results that a function names), `fieldwise_*` and `destructor_*`
(initializers and destructors), `repeat_*` (which overload an operator
takes), `method_value_*`, `bound_method_*` and `list_bound_*` (methods that
are not called), `function_*`, `range_*`, `choose_*` and `one_*` (an
overloaded name where a type is expected), `used_*` and `unused_*` (functions
used as values), `field_named_*` and `deinit_*` (fields with the name of a method).

## Rules

- **A function that is only named is never instantiated.** `_ = f` and the
  statement `f` accept a function whose body has an error of
  instantiation. A variable that holds `f` and is never used is another
  matter: the build modes disagree there (D-0014, #1184).
- **A struct declares each name once.** A field `__init__` beside an
  initializer and a field `__deinit__` beside a destructor are `duplicate`,
  like a field beside a method of its name. A field may have the name of any
  method that the struct does not declare; one named `__deinit__` crashes the
  compiler (`docs/conformance/compiler-bugs/issue-1431.json`), so it has no
  probe.
- **A program's own `len`, `print` or `range` hides the library's**, also when
  the program declares several: only its own are candidates for a call. What
  the language does by itself, a `for` loop over a list, does not call them.
- **`range` is several functions of one name.** As the type of a variable it
  is `ambiguousCall`. Where a value of a type is expected it is
  `typeMismatch`, as for the overloads of a program, unless one of them has
  that type.
- **The elements of `range(a, b)` are of the type of `a` and `b`**, and its
  length is an `Int`. A length above `Int.MAX` ends the program where the
  model stops (D-0008).

`behind.json` lists what is left, a reversed range in a variable or a field
(#1825).
