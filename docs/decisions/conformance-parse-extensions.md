# Current decisions: syntax errors in extensions of a struct

This page continues [conformance-parse-rejections.md](conformance-parse-rejections.md)
with the syntax errors of `__extension` (#2503). The rule of extensions is in
[tests/sweep/extensions](../../tests/sweep/extensions/README.md). The programs
are in `tests/parse/extension_*.cases.json`, recorded with the nightly
1.4.0.dev2026121305 on 2026-12-30.

The model has no extensions yet. So a program on which its syntax error is on
another line, or which it should accept, is excused by #2503, and no `#guard`
pins a row. The change that adds extensions takes off the excuses and writes
the guards.

| Program | Compiler's first error |
|---|---|
| `__extension` with no name, `__extension 4:`, `__extension "P":` | expected extension name |
| `__extension P` with no colon, also after `P(T)`; `__extension P, Q:`; `__extension P -> T:` | expected ':' in extension definition |
| `__extension P:` with an empty body | body must not be empty |
| `__extension P[n: Int]:`, `__extension P[Int]:`, `__extension P[]:` | cannot specify parameter declarations on extensions |
| `__extension P: def f(self): pass` | 'def' statement must be on its own line; for a decorator there, decorator must be followed by a definition on the next line |
| `var x: Int`, `var x = 1`, `x: Int` or `x = 1` in the body | global variables are not supported, with `var`; bare expressions must not appear within extensions, without it |
| An expression in the body | bare expressions must not appear within extensions |
| `if`, `for`, `while`, `with`, `try`, `return` or `raise` in the body | 'if' must be contained in a function, and so on; 'return' must be inside a function; 'raise' requires a surrounding 'try' block |
| `struct`, `trait`, `enum` or `__extension` in the body | nested trait not supported here; for the others, unsupported op in lit lowering |
| `__extension` in a function, a method, a struct or a trait | extension inside a function not supported here; nested extension not supported here; nested extension in a trait not supported here |
| A decorator before `__extension` | internal error: checked by stmt parser |
| `__extension` as the name of a function, a struct, a trait, a constant, a variable, a parameter or a field; as the name of a method it is accepted | '__extension' cannot be used as a function name in this context; expected struct name; expected trait name; expected argument name; expected name for 'var' declaration; unexpected token in expression |
| `extension P:` | expressions must not appear at file scope |
| `P(T T)`, `P(T,, U)`, `P(T:` or `P(T))` after `__extension`; `P(T,)` and `P()` are accepted | expected ')' for conformance list; unexpected token in expression; expected ':' in extension definition |
| `where` in the list of traits or after the name | 'where' clauses in conformance lists are only supported on structs; expected ':' in extension definition |
| A syntax error in a method of an extension, or a line of its body at a wrong column | the same as in the body of a struct |
| A field in the body, before a wrong name or a syntax error of a later declaration | global variables are not supported |

## When they are reported

- The name and the colon are read with the file, so their errors come before
  those of any declaration.
- Brackets, a decorator, `where` and a wrong line of the body are met when
  the extension has its turn among the declarations: after an error in the
  body of a function above it, and before one below it (`ow_fn_then_*` in
  `tests/sweep/extensions-order`).
- The error of a decorator stands on the last line before the decorator that
  is not empty. That and "unsupported op in lit lowering" are errors from
  inside the compiler, with a draft in
  `docs/conformance/compiler-bugs/issue-2503-internal-errors.json`. The
  second comes after every other error of the program.

`from x import y` in the body is rejected too, "'import' statements must be at
module or function scope". The model accepts it today, which no excuse covers,
so it is a probe of the sweep, `r_import_in_body`. It moves to this table with
the change that rejects it. So does `__extension` with no name below a function
with a wrong name in its body, where the first is reported.
