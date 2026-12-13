# Current decisions: which syntax error comes first

This page continues [conformance-parse-rejections.md](conformance-parse-rejections.md)
with the order of the compiler's syntax errors, which the model follows
(#1035). As there, each shape is pinned by a `#guard` test and has no
suite program.

## The rule

The compiler reports syntax errors in two phases, each in the order of the
file:

1. Lines at the top level that start no declaration, and declarations with
   no bindable name.
2. Everything else: signatures, struct members, bodies and empty bodies.

So an error of the first phase is reported even when an error of the
second stands earlier in the file. The model reads the whole list of
tokens for a first-phase error (`fileScopeError`,
`lean/MojoGrimoire/Parse/FileScope.lean`) before it parses any
declaration. It does not recover from errors.

## Probes

The first phase also holds an indented line after a top-level `from`,
`import`, `pass`, `break`, `continue` or `...`, which open no block.

Probed against the nightly 1.3.0.dev2026111905 on 2026-12-12 and
2026-12-13. Each guard is in `ErrorOrder.lean`. There `bad` is a
function whose body has a syntax error at line 2, `main1` is a `main`,
and line 4 is the line after `bad`.

| Program | Compiler's first error | Guard |
|---|---|---|
| A body that holds only a docstring, a body with a syntax error, then `x` | expressions must not appear at file scope, at the `x` | `syntaxAt (main1 ++ […]) 11` |
| A body that holds only a docstring, then a `main` with a syntax error | body must not be empty, at the docstring | `match readLines […] with …` |
| `bad`, then an expression, a string, `var`, `alias`, `if`, `while`, `return`, `; pass`, `class`, a `comptime if`, `for`, `while` or `assert`, or `pass; print(2)` | at line 4 | `syntaxAt (bad ++ [s] ++ main1) 4` and one more |
| A bad signature or a bad struct member, then `x` | at the `x` | `syntaxAt (["def h(x):", …]) 4` and two more |
| `bad`, then `def`, `struct` or `trait` with no name, `_` or a keyword for a name | at line 4 | `syntaxAt (bad ++ [s, "    pass"] ++ main1) 4` |
| `x` before or after `def ():` | the earlier one | `syntaxAt (["x", "def ():", …]) 1` and one more |
| `bad`, then a named declaration, a `comptime` constant, a decorator, `from`, or `pass`, `...`, `break` or `continue` alone | at line 2 | `syntaxAt (bad ++ [s] ++ main1) 2` and four more |
| `bad`, then `from` or a bare `pass`, `...`, `break` or `continue`, then an indented line | at the indented line | `syntaxAt (bad ++ [s, "    x"] ++ main1) 5` |
| `bad`, then a declaration on one line, then an indented line | at line 2 | `syntaxAt (bad ++ [s, "    pass"] ++ main1) 2` |
| `bad`, then `def h():` with `print(1)` at column zero | at the `print` | `syntaxAt (bad ++ ["def h():", "print(1)"] ++ main1) 5` |
| `"""m"""`, the module's docstring, then `x` | at the `x`; the docstring is accepted | `syntaxAt (["\"\"\"m\"\"\"", "x"] ++ main1) 2` |
| An indented first line, then `x` | at the first line | `syntaxAt (["  y", "x"] ++ main1) 1` |

The model still rejects the module's docstring itself (#1008), so it
reports a file that has one and no first-phase error at line 1.
