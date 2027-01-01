# Feature: rare forms of the accepted syntax

A feature of the rule loop, the rest of the accepted syntax (#1600)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). It
completes the rule of [syntax](../syntax/README.md), whose points it refers to,
that of decorators in [small-forms](../small-forms/README.md#decorators) and that of
unknown ones in [decorator-arguments](../decorator-arguments/README.md).

## Rule

### Names

1. **`Self` is no name for anything.** A variable, a parameter, also one in brackets, a
   function, a struct, a constant and the name after `except` cannot be `Self`: a syntax
   error (`self_*` in `tests/parse/syntax_forms.cases.json`). A parameter in brackets
   cannot be `_` or `None` either (`discard_bracket_*`, `none_bracket`). In an assignment without `var` it
   is looked up, and is `unknownVariable` outside a struct (`self_read`, `self_typed`).
2. **Any text on one line in backticks is a name**, with spaces, dots, brackets and quotes
   in it (`bt_*`). A private character of Unicode is one of them, and another than the character
   that the model writes with it: `` `a b` `` is not the name with U+E020 for the space. The model takes
   them for one, and so its own names of `std.complex` too (`pu_*`, #2501).
3. **A parameter without a type** is `invalidType` with the signature, in its turn among
   the types (`notype_*`). A receiver and `out` need none.
4. **`/` in brackets**, `def f[n: Int, /, m: Int]`: the parameters before it take their
   arguments only by position, and one given by name is `unexpectedKeyword` (`ps_*`).

### Lines that mean nothing

5. **Decorators before `pass` or `...`** are read and not looked at (`dp_*`).
6. **A docstring after a constant** is one string on its line, or alone on the line below
   it, also a deeper one (`ds_*`). After a constant that is a string, a string is a part of it.
7. **`;` at file scope** separates imports, constants and `pass` (`fi_*_semi*`).
8. **`raise` outside every function** is `raisingCall`. It has the place of a syntax error: at file
   scope it comes before the error of any body, also a syntax error above it (`fi_raise_*`,
   `raise_2`), and in a struct or a trait in turn (`fi_struct_raise_*`, `raise_5` to `raise_7`,
   `raise_17`). Its expression is read and not looked at, and what follows the expression is not read (`raise_4`,
   `raise_12`). An error of syntax in the expression comes first (`tests/parse/raise_outside.cases.json`).
9. **`async def`** is checked as any function (`fi_async_bad`). A call gives a coroutine
   (`fi_async_call`), and `main` cannot be one (`fi_async_main`).

### Assignments

10. **The value of a target in a chain**, `a = P = e`:
    - an element: the element, or `None` where a `__setitem__` stores it (`cv_elem_*`,
      `cv_elem_dict`). A getter that returns a reference runs once, before `e`
      (`cv_elem_getitem_ref`);
    - `_`: the value `e` itself, moved, and converted first for `_: T` (`cv_disc*`);
    - a tuple of targets: a value that no use may read, `uninitializedUse` (`cv_tuple*`);
    - `ref r` cannot take the value of another target: `escapingReference`.
11. **The indices in all targets** are evaluated from left to right, then the value, and
    then each target is stored, the last first.
12. **`p: T` alone** asks that `p` can change, and evaluates an element. **`var x, y: T`**
    declares each name with its part of `T`. Without a type or a value, `var x, y`, `ref x` and
    `var x += e` are `invalidType`. `ref x: T` declares a name that nothing may read.
13. **A target of `for` is any expression** up to the `in`. One that is no place is
    `immutablePlace`, after the names in it and in the iterable, and before the body.

### Expressions

14. **`a var b` and `a ref b`** are read as an operator that no type has, after the names
    of both (`iv_*`, `vi_call`).
15. **Several indices may be slices**, `m[0:1, 2]`. No type of the library takes one:
    `noMatchingMethod` (`sl_*`).
16. **`...` is a value** of a type of its own, which nothing prints, converts or compares
    (`el_*`). It is copied, held in lists and tuples and passed to generic functions (`dots_*`). A statement
    `...` does nothing, and in the brackets of a type `...` leaves parameters open.
17. **A function named alone** does nothing. An overloaded one is `ambiguousCall`.

### Expressions as decorators

18. **Before a struct**, any expression may follow the `@`. Its error is the first in it: an
    undeclared name, an attribute that is missing (`s_struct_member`), arguments that do not fit
    (`s_g3`, `s_gkw_bad`, `s_gty`). One without an error is `invalidDecorator` (`s_*`).
19. **Before a function**, a name, `@f(…)` and `@a.b(…)` follow the same rule (`f_*`,
    `dp_call_dotted`), and any other expression is a syntax error, after the errors of the
    signature (`dp_dotted_order`).
20. **Before a trait** every decorator but those that a trait knows is `invalidDecorator`,
    whatever its names (`t_*`).

## Rejections with no class

| Diagnostic | Probes |
| --- | --- |
| operator not yet supported | `vi_call*`, `as_e_*_infix`, `iv_stmt_known` |
| `var` or `ref` patterns are only valid on the left side of an assignment | `self_var_method`, `self_ref_method` |
| can't use starred expression here | `fv_star_known` |
| package 'std' has no declaration 'math' | `s_lib_dot` |

The compiler reports these where it reads the line, so another error of syntax before
them comes first. The programs whose errors have a place in the text are in
`tests/parse/syntax_forms.cases.json`.

## Status

The model follows these points (`Parse/PlainLines.lean`, `Parse/ChainValues.lean`, `Parse/ChainPlaces.lean`,
`Parse/UndeclaredNames.lean`, `Parse/EllipsisValues.lean`, `Parse/FileScope.lean`, `Parse/Assignment.lean`, `Check/Decorators.lean`).
`behind.json` lists what it leaves out: `...` as the only index of a list and in a
`List` without its type (`dots_21`, `dots_34`, `dots_55`), the call of an `async` function (point 9), and in decorators the number of the
arguments of a call in `@align(…)` and the place of `@a.b` after the signature, and a constant in a struct of one
line, `struct P: comptime K = 4` (`st_oneline_*`).
