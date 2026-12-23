# Current decisions: which syntax error comes first

This page continues [conformance-parse-rejections.md](conformance-parse-rejections.md)
with the order of the compiler's syntax errors, which the model follows
(#1035). As there, each shape is pinned by a `#guard` test and has no
suite program.

## The rule

The compiler reports syntax errors in two phases, each in the order of the
file:

1. Errors of the file: top-level lines that start no declaration,
   declarations with no bindable name, unterminated strings and unexpected
   characters.
2. Everything else: signatures, struct members, bodies, empty bodies and
   lines at the column of no block.

So an error of the first phase is reported even when an error of the
second stands earlier in the file. The first phase also holds an indented
line after a top-level `from`, `import`, `pass`, `break`, `continue` or
`...`, which open no block.

The model finds the first phase before it parses any declaration
(`firstFileError`, `lean/MojoGrimoire/Parse/FileScope.lean`). The lexer
stops at an error in the characters, and reads on past a bad dedent
(`Lexed`). After an error in a declaration the model goes on with the next one
(`lean/MojoGrimoire/Parse/Cut.lean`).

## The full rule

The probes of #1600 found that the compiler's order is finer, on the
nightly 1.4.0.dev2026121305. Its second phase checks syntax and types
together, so a type error comes before a syntax error of a later statement.
Methods come after all free functions, and `import` statements belong to
the first phase. The model follows this for a program of one file: it puts a
name that nothing declares in the place of each syntax error, and takes the
first error of that program (`readProgram`, `lean/MojoGrimoire/Parse/FirstError.lean`). For a program of
several files it still reports every syntax error first. The
[feature's README](../../tests/sweep/syntax/README.md) states the rule, in
points 12 and 13. Its programs are in `tests/parse/syntax_N.cases.json`,
each with the line of the compiler's first error. `excused` marks those for
which the model reports another line.

## More reserved words

`enum`, `union` and `guard` are reserved words, and so are `type_of`,
`origin_of` and `conforms_to`, which stand only before a `(`: as a name
where one is declared or used, each is a syntax error on both sides, probed
against the nightly 1.4.0.dev2026121305 on 2026-12-23 (#1600). A method and
a name after `.` may have them. The programs are `reserved_prose_enum_…`,
`reserved_prose_type_of_…` and so on in `tests/parse/reserved_8.cases.json`.
`guard` alone on a line starts a statement, whose missing condition the
compiler reports at the next token; the model reports the word (#1810).

## Probes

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
| `x`, then a body with an unterminated string, an unexpected character or an open `\"\"\"` | at the `x` | `syntaxAt (["x", "def f():", s] ++ main1) 1` |
| `bad`, then a body with such an error | at the string or character | `syntaxAt (bad ++ ["def f():", s] ++ main1) 5` |
| A body with an unexpected character, then `x` | at the character | `syntaxAt (["def f():", "    print($)", "x"] ++ main1) 2` |
| A bad dedent beside a body error, in either order | the earlier one | `syntaxAt (bad ++ misindented ++ main1) 2` and two more |
| A bad dedent, then `x` or an unterminated string | at the later one | `syntaxAt (misindented ++ ["x"] ++ main1) 4` and two more |

The members of a struct or a trait have a first phase of their own: a line
that is no member, and a member with no name, come before the errors in the
members' types and bodies (`checkMembers`, #1600).
