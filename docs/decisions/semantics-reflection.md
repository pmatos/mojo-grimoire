# Current decisions: `type_of` and reflection

This page continues [semantics-compile-time.md](semantics-compile-time.md) with
`type_of(e)` and `reflect[T]` (#1946). The rules and their probes are in
[tests/sweep/type-of](../../tests/sweep/type-of/README.md) and
[tests/sweep/reflection](../../tests/sweep/reflection/README.md).

## Nothing of them is left when the program runs

`MojoGrimoire.Comptime.expand` replaces `type_of(e)` by a type and each
question to `reflect[T]` by a constant. The later chapters of the model see
neither.

`field_ref[i](x)` is the one question that runs. It becomes a call of a function
that takes `x` and returns a reference to its field. So it borrows the whole of
`x`, as the compiler's does, with no rule of its own. A place `x.f` would borrow
the field alone.

## `type_of(e)` is a name until the pass comes to it

The parser cannot know the type of `e`, so it keeps the text, as it does for
`P[n + 1]`. `MojoGrimoire.Comptime.typeOfMeaning` reads it in the scope where it
stands.

`e` has all the errors of an expression that stands there, but it does not run
and is no use. So the pass that checks every declaration also checks a function
of its own that takes the variables of `e` as arguments and holds `e` alone
(`MojoGrimoire.Comptime.errorOf`). Its error is reported for the statement
around. Rejected: `_ = e` before the statement, which would use the variables, so
that a value that was moved away could not be named.

## A literal type is no type of the running program

`type_of(3)` has the one value `3`. A variable of this type becomes a name for
the literal, as a constant is, and is not stored. An assignment to it is checked
and dropped. `type_of(f)` for a function `f` works the same way. A field of such
a type is stored as one of the ordinary type, and an assignment to it is checked
in the same way (`MojoGrimoire.Comptime.literalPlace?`). A parameter or a result
of such a type is outside the subset.

## Known and unknown answers

Where a declaration is checked for all values of its parameters, an answer about
a type parameter is an unknown value (`MojoGrimoire.Comptime.symbolFor`), and the
type of its field an archetype with no bounds. The number of fields and what
they conform to are known in each instance. Names and `is_struct()` never are, so
they prove no claim.

## Traits of types that hold values

`conforms_to(Optional[X], Copyable)` is the question `conforms_to(X, Copyable)`.
`MojoGrimoire.Comptime.traitParts` says this for lists, arrays, tuples and
`Optional`, for each trait. The table was compared with the compiler's on 28
types and 18 traits, with no difference.

`String` is `ImplicitlyCopyable`. So a generic function bounded by that trait
takes one, and may now fit beside another function. The choice between
functions with parameters in brackets follows the rule for all overloads of
[variadic-overloads](../../tests/sweep/variadic-overloads/README.md)
(`MojoGrimoire.Comptime.chosenRival`).

## What waits

- `source_location`, `call_location`, and the names of functions
  (`sl_*`, `cl_*`, `ff_*`): no program that the project aims at needs them.
- The fields of the types of the library, and the text of a parameter that is a
  list, a function or variadic (`nm_list`, `nm_fnparam`, `nm_vari*`).
- `type_of` of an iterator or a view (`ty_iter`, `ty_view`, `nm_span`).
- Expressions that the parser does not read yet, such as an element of a list
  literal, a lambda or a dictionary (`lit_*`, `ta_closure*`, `ta_walrus*`).
- An argument of a call named in its own result, `-> P[type_of(p).n]` for
  `p: P[_]` (`use_ret_param`).
