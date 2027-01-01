# Current decisions: syntax errors in extensions of a struct

This page continues [conformance-parse-rejections.md](conformance-parse-rejections.md)
with the syntax errors of `__extension` (#2503). The rule of extensions is in
[tests/sweep/extensions](../../tests/sweep/extensions/README.md). The programs
are in `tests/parse/extension_*.cases.json`, recorded with the nightly
1.4.0.dev2026121305 on 2026-12-30.

Each is pinned by a `#guard` in `ExtensionSyntax.lean`, in
`lean/MojoGrimoireTest/Driver/`. There `lineOf ls` is the line of the error of the
program with the lines `ls` after a struct on two lines, `headError h` says that an
extension with the head `h` has its error on line 3, and `bodyLine ls` is the line of the
error of an extension with the body `ls`, whose first line is line 4.

| Program | Compiler's first error | Guard |
|---|---|---|
| `__extension` with no name, `__extension 4:`, `__extension "P":` | expected extension name | `["__extension:", …].all headError` |
| `__extension P` with no colon, also after `P(T)`; `__extension P, Q:`; `__extension P -> T:` | expected ':' in extension definition | `["__extension P", …].all headError` |
| `__extension P:` with an empty body | body must not be empty | the guard over `[["__extension P:"], …]` |
| `__extension P[n: Int]:`, `__extension P[Int]:`, `__extension P[]:` | cannot specify parameter declarations on extensions | `["__extension P[n: Int]:", …].all headError` |
| `__extension P: def f(self): pass` | 'def' statement must be on its own line; for a decorator there, decorator must be followed by a definition on the next line | the guard over `["__extension P: def f(self): pass", …]` and one more |
| `var x: Int`, `var x = 1`, `x: Int` or `x = 1` in the body | global variables are not supported, with `var`; bare expressions must not appear within extensions, without it | the guard over `["var x: Int", …]` |
| An expression in the body | bare expressions must not appear within extensions | the same |
| `if`, `for`, `while`, `with`, `try`, `return` or `raise` in the body | 'if' must be contained in a function, and so on; 'return' must be inside a function; 'raise' requires a surrounding 'try' block | `["if True:", …].all fun l => bodyLine [l, "    pass"] == some 4`, and for `return` and `raise` the one before |
| `struct`, `trait`, `enum` or `__extension` in the body | nested trait not supported here; for the others, unsupported op in lit lowering | the same as for `if` |
| `__extension` in a function, a method, a struct or a trait | extension inside a function not supported here; nested extension not supported here; nested extension in a trait not supported here | `lineOf ["def g():", "    __extension P:", …] == some 4` and one more |
| A decorator before `__extension` | internal error: checked by stmt parser | `["@fieldwise_init", "@nope"].all …` and one more |
| `__extension` as the name of a function, a struct, a trait, a constant, a variable, a parameter or a field; as the name of a method it is accepted | '__extension' cannot be used as a function name in this context; expected struct name; expected trait name; expected argument name; expected name for 'var' declaration; unexpected token in expression | the guard over `["def __extension(): pass", …]` and one more |
| `extension P:` | expressions must not appear at file scope | the same |
| `P(T T)`, `P(T,, U)`, `P(T:` or `P(T))` after `__extension`; `P(T,)` and `P()` are accepted | expected ')' for conformance list; unexpected token in expression; expected ':' in extension definition | `["P(AnyType AnyType):", …].all …` and one more |
| `where` in the list of traits or after the name | 'where' clauses in conformance lists are only supported on structs; expected ':' in extension definition | the same, and `headError` for `where` after the name |
| A syntax error in a method of an extension, or a line of its body at a wrong column | the same as in the body of a struct | the guard over `["def f(self): print(1 +)", …]` and two more |
| A field in the body, before a wrong name or a syntax error of a later declaration | global variables are not supported | `lineOf ["__extension P:", "    var x: Int", "def g(): print(1 +)"] == some 4` |
| `from x import y` in the body | 'import' statements must be at module or function scope | `bodyLine ["from std.math import sqrt"] == some 4` |
| Brackets, or a field in the body, in a later extension below a function with a wrong name | cannot specify parameter declarations on extensions; global variables are not supported | the guards over `["__extension P: pass", "def g(): print(nope)", …]` |
| A field in the body of an extension, in a file that the program imports a name of | global variables are not supported | the guard on `syntaxError` with two files |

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

`__extension` with no name below a function with a wrong name in its body is
reported first.
